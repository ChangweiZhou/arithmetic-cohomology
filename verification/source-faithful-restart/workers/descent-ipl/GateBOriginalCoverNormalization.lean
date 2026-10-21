import GateBOriginalCoreNormalization

/-! Normalize EVERY actual core cover at EVERY actual generic fiber point in
the same original source closure. This preserves marks needed for geometric
base change; it supplies no unramifiedness or whole Gate B conclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBOriginalCoverNormalization
open NumberField Polynomial Iut.Anabelian AffOrbicurve IntermediateField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open GateBOriginalCoreNormalization

private theorem marked_extension
    {k Ω A B : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [CommRing A] [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B]
    [IsIntegrallyClosed B] [Algebra.FiniteType k B]
    (z : Ω) (L : IntermediateField (K₀ k z) Ω) [FiniteDimensional (K₀ k z) L]
    (ψ : A ≃ₐ[k] coordRing k z L)
    (ιA : A →ₐ[k] Ω) (ιB : B →ₐ[k] Ω) (hιB : Function.Injective ιB)
    (hψ : ∀ a, ((ψ a : L) : Ω) = ιA a)
    (f : A →ₐ[k] B) (hf : Function.Injective f) (hi : f.toRingHom.IsIntegral)
    (hvalue : ∀ a, ιB (f a) = ιA a) :
    ∃ (L' : IntermediateField (K₀ k z) Ω) (_ : FiniteDimensional (K₀ k z) L')
      (hL : L ≤ L') (ψB : B ≃ₐ[k] coordRing k z L'),
      (∀ b, ψB (f (ψ.symm b)) = ringMap z hL b) ∧
      (∀ x, ((ψB x : L') : Ω) = ιB x) := by
  let g := f.comp ψ.symm.toAlgHom
  have hg : Function.Injective g := hf.comp ψ.symm.injective
  have hgi : g.toRingHom.IsIntegral :=
    (ψ.symm.toRingHom.isIntegral_of_surjective ψ.symm.surjective).trans _ _ hi
  have hgvalue : ∀ b, ιB (g b) = coordRingVal z b := by
    intro b
    change ιB (f (ψ.symm b)) = _
    rw [hvalue]
    have h := hψ (ψ.symm b)
    rw [ψ.apply_symm_apply] at h
    exact h.symm
  exact GateBMarkedNormalization.exists_marked_coordRing z B g hg hgi ιB hιB hgvalue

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

/-- Literal value of each actual cover point, using the one source closure map. -/
def coverValue (X : Cover h27 D S) (t : Fiber h27 D S X) :
    X.curve.A →ₐ[WholeField D] Ω :=
  (closureValueAlgHom h27 D S w).comp t.val

theorem coverValue_core (X : Cover h27 D S) (t : Fiber h27 D S X)
    (a : S.core.A) :
    coverValue h27 D S w X t (X.toCore.f a) = coreValue h27 D S w a := by
  exact congrArg (closureValueAlgHom h27 D S w)
    (congrArg (fun f : S.core.A →ₐ[WholeField D] Closure h27 D S => f a) t.property)

/-- A generic fiber point of a finite integral core cover is an actual embedding. -/
theorem coverValue_injective (X : Cover h27 D S) (t : Fiber h27 D S X) :
    Function.Injective (coverValue h27 D S w X t) := by
  letI : Algebra.IsIntegral S.core.A X.curve.A := ⟨X.toCore.isIntegral⟩
  have hk : RingHom.ker (coverValue h27 D S w X t).toRingHom = ⊥ := by
    apply Ideal.eq_bot_of_comap_eq_bot (R := S.core.A)
    ext a
    change coverValue h27 D S w X t (X.toCore.f a) = 0 ↔ a = 0
    rw [coverValue_core]
    exact map_eq_zero_iff _ (coreValue_injective h27 D S w)
  intro a b hab
  have hz : a - b ∈ RingHom.ker (coverValue h27 D S w X t).toRingHom := by
    change coverValue h27 D S w X t (a - b) = 0
    rw [map_sub, hab, sub_self]
  rw [hk, Ideal.mem_bot] at hz
  exact sub_eq_zero.mp hz

set_option maxHeartbeats 1000000 in
/-- Apply prescribed-embedding normalization to the original cover and original
fiber point. Both its base map and every point-coordinate value are retained. -/
theorem exists_originalCoverNormalization
    (z : Ω) (L : IntermediateField (K₀ (WholeField D) z) Ω)
    [FiniteDimensional (K₀ (WholeField D) z) L]
    (ψ : S.core.A ≃ₐ[WholeField D] coordRing (WholeField D) z L)
    (hψ : ∀ a, ((ψ a : L) : Ω) = coreValue h27 D S w a)
    (X : Cover h27 D S) (t : Fiber h27 D S X) :
    ∃ (L' : IntermediateField (K₀ (WholeField D) z) Ω)
      (_ : FiniteDimensional (K₀ (WholeField D) z) L')
      (hL : L ≤ L')
      (ψX : X.curve.A ≃ₐ[WholeField D] coordRing (WholeField D) z L'),
      (∀ b, ψX (X.toCore.f (ψ.symm b)) = ringMap z hL b) ∧
      (∀ x, ((ψX x : L') : Ω) = coverValue h27 D S w X t x) := by
  exact marked_extension z L ψ (coreValue h27 D S w) (coverValue h27 D S w X t)
    (coverValue_injective h27 D S w X t) hψ X.toCore.f X.toCore.injective
    X.toCore.isIntegral (coverValue_core h27 D S w X t)

end Iut.SourceFaithful.GateBOriginalCoverNormalization
#print axioms Iut.SourceFaithful.GateBOriginalCoverNormalization.coverValue_injective
#print axioms Iut.SourceFaithful.GateBOriginalCoverNormalization.exists_originalCoverNormalization
