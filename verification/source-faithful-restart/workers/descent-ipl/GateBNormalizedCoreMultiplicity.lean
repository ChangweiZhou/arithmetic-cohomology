import GateBCompletedCoreCompositum
import GateBCompletedCoreNormalization
import GateBCoreMultiplicityTransport

/-! Carry the DERIVED actual stabilizer split onto the SAME marked normalized
core rings. These are the exact base-core multiplicity hypotheses needed by
etale_bc; no point correspondence or root-stack compatibility is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBNormalizedCoreMultiplicity
open NumberField Polynomial Iut.Anabelian AffOrbicurve IntermediateField
open scoped TensorProduct
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyNativeCoreBaseChange
open LocalSourceAssemblyOriginalFunctionClosure
open GateBOriginalCoreNormalization GateBLocalNormalization GateBCompletedCoreNormalization

private theorem marked_coordinate_square
    {k K Ω A B : Type u} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra K B]
    (z : Ω) (Lg : IntermediateField (K₀ k z) Ω)
    (Ll : IntermediateField (K₀ K z) Ω)
    [FiniteDimensional (K₀ k z) Lg] [FiniteDimensional (K₀ K z) Ll]
    (ψg : A ≃ₐ[k] coordRing k z Lg) (ψl : B ≃ₐ[K] coordRing K z Ll)
    (ιg : A →ₐ[k] Ω) (ιl : B →ₐ[K] Ω)
    (hψg : ∀ a, ((ψg a : Lg) : Ω) = ιg a)
    (hψl : ∀ a, ((ψl a : Ll) : Ω) = ιl a)
    (g : A →+* B) (hg : ∀ a, ιl (g a) = ιg a)
    (hL : ∀ x ∈ Lg, x ∈ Ll) (a : A) :
    ψl (g a) = bcMap hL (ψg a) := by
  apply coordRingVal_injective z
  change ((ψl (g a) : Ll) : Ω) = ((bcMap hL (ψg a) : Ll) : Ω)
  rw [hψl, coe_bcMap, hψg]
  exact hg a

private theorem equiv_comap_ne_bot
    {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (p : Ideal B) (hp : p ≠ ⊥) : p.comap e.toRingHom ≠ ⊥ := by
  intro hz
  have h := AffOrbicurve.comap_comap_symm e.symm p
  simp only [RingEquiv.symm_symm] at h
  rw [hz, Ideal.comap_bot_of_injective e.symm.toRingHom e.symm.injective] at h
  exact hp h.symm

private theorem ideal_square
    {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : C →+* D) (α : A →+* C) (β : B →+* D)
    (hs : ∀ a, β (f a) = g (α a)) (q : Ideal D) :
    (q.comap β).comap f = (q.comap g).comap α := by
  ext a
  change β (f a) ∈ q ↔ g (α a) ∈ q
  rw [hs]

def transportMultiplicity {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (m : Ideal A → ℕ) : Ideal B → ℕ := fun q => m (q.comap e.toRingHom)

def StabilizerBaseChange {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (mA : Ideal A → ℕ) (mB : Ideal B → ℕ) : Prop :=
  ∀ (q : Ideal B), q.IsMaximal →
    (q.comap f = ⊥ → mB q = 1) ∧ (q.comap f ≠ ⊥ → mB q = mA (q.comap f))

private theorem transport_stabilizers
    {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : C →+* D) (α : A ≃+* C) (β : B ≃+* D)
    (mA : Ideal A → ℕ) (mB : Ideal B → ℕ)
    (hs : ∀ a, β (f a) = g (α a))
    (hgen : ∀ (p : Ideal B), p.IsMaximal → p.comap f = ⊥ → mB p = 1)
    (hnon : ∀ (p : Ideal B), p.IsMaximal → p.comap f ≠ ⊥ → mB p = mA (p.comap f)) :
    StabilizerBaseChange g (transportMultiplicity α mA) (transportMultiplicity β mB) := by
  intro q hq
  have hp : (q.comap β.toRingHom).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ β.surjective
  have he := ideal_square f g α.toRingHom β.toRingHom hs q
  constructor
  · intro hz
    apply hgen _ hp
    rw [he, hz]
    exact Ideal.comap_bot_of_injective α.toRingHom α.injective
  · intro hz
    have hn : (q.comap β.toRingHom).comap f ≠ ⊥ := by
      rw [he]
      exact equiv_comap_ne_bot α _ hz
    change mB (q.comap β.toRingHom) = mA ((q.comap g).comap α.toRingHom)
    rw [hnon _ hp hn, he]

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)
local notation "Ω" => FunctionClosure h27 D w
local instance : Algebra (WholeField D) Kw := (finiteValue D w).toAlgebra
local instance : SMul (WholeField D) Kw := (finiteValue D w).toAlgebra.toSMul
local instance : Module (WholeField D) Kw := (finiteValue D w).toAlgebra.toModule
local instance : Algebra (WholeField D) Ω :=
  ((functionFieldBase h27 D w).comp (finiteValue D w)).toAlgebra
local instance : SMul (WholeField D) Ω :=
  (((functionFieldBase h27 D w).comp (finiteValue D w)).toAlgebra).toSMul
local instance : Module (WholeField D) Ω :=
  (((functionFieldBase h27 D w).comp (finiteValue D w)).toAlgebra).toModule
local instance : IsScalarTower (WholeField D) Kw Ω :=
  IsScalarTower.of_algebraMap_eq (R := WholeField D) (S := Kw) (A := Ω) fun _ => rfl

private theorem completedCoreValue_global (a : S.core.A) :
    completedCoreValue h27 D S w
      (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w) a) =
      coreValue h27 D S w a := by
  change completedValue h27 D S w ((coreCoordinateBaseChange h27 D S w).symm
    (coreCoordinateBaseChange h27 D S w (1 ⊗ₜ[WholeField D] a))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact (completedValue_original h27 D S w a).trans (coreValue_source h27 D S w a).symm

variable (z : (FunctionClosure h27 D w)) (Lg : IntermediateField (K₀ (WholeField D) z) (FunctionClosure h27 D w))
  (Ll : IntermediateField (K₀ (Iut.localCompletion (D.V.sectFin w)) z) (FunctionClosure h27 D w))
  [FiniteDimensional (K₀ (WholeField D) z) Lg] [FiniteDimensional (K₀ (Iut.localCompletion (D.V.sectFin w)) z) Ll]
  (ψg : S.core.A ≃ₐ[WholeField D] coordRing (WholeField D) z Lg)
  (ψl : LocalCoreRing D w ≃ₐ[(Iut.localCompletion (D.V.sectFin w))] coordRing (Iut.localCompletion (D.V.sectFin w)) z Ll)
  (hψg : ∀ a, ((ψg a : Lg) : (FunctionClosure h27 D w)) = coreValue h27 D S w a)
  (hψl : ∀ a, ((ψl a : Ll) : (FunctionClosure h27 D w)) = completedCoreValue h27 D S w a)
  (hL : ∀ x ∈ Lg, x ∈ Ll)
include S ψg ψl hψg hψl hL

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- The normalized base-change ring map is FORCED by every original value. -/
theorem normalized_coordinate_square (a : S.core.A) :
    ψl (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w) a) =
      bcMap hL (ψg a) :=
  marked_coordinate_square z Lg Ll ψg ψl (coreValue h27 D S w)
    (completedCoreValue h27 D S w) hψg hψl
    (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w))
    (completedCoreValue_global h27 D S w) hL a

/-- Both normalized branches, with contraction zero treated separately. -/
theorem normalized_stabilizers :
    StabilizerBaseChange (bcMap hL)
      (transportMultiplicity ψg.toRingEquiv S.core.mult)
      (transportMultiplicity ψl.toRingEquiv (GateBCoreMultiplicityTransport.LocalizedCore D w).mult) := by
  exact transport_stabilizers
    (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w))
    (bcMap hL) ψg.toRingEquiv ψl.toRingEquiv S.core.mult
    (GateBCoreMultiplicityTransport.LocalizedCore D w).mult
    (normalized_coordinate_square h27 D S w z Lg Ll ψg ψl hψg hψl hL)
    (fun q _ hq => GateBCoreMultiplicityTransport.core_stabilizer_generic h27 D S w q hq)
    (fun q _ hq => (GateBCoreMultiplicityTransport.core_stabilizer_nongeneric h27 D S w q hq).2)

end Iut.SourceFaithful.GateBNormalizedCoreMultiplicity
#print axioms Iut.SourceFaithful.GateBNormalizedCoreMultiplicity.normalized_coordinate_square
#print axioms Iut.SourceFaithful.GateBNormalizedCoreMultiplicity.normalized_stabilizers
