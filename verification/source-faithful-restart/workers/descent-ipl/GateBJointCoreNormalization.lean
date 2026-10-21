import GateBCompletedCoreNormalization
import GateBCompletedCoreCompositum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Joint global/completed normalization on the SAME original parameter and
source closure. Both fields/ring equivalences and their marked values are
constructed, and the local field is the actual constants compositum. This
supplies no root-stack pullback, inertia fixedness or full Gate B diagram. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBJointCoreNormalization
open NumberField Polynomial Iut.Anabelian AffOrbicurve IntermediateField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyNativeCoreBaseChange
open LocalSourceAssemblyOriginalFunctionClosure GateBLocalNormalization
open GateBOriginalCoreNormalization GateBCompletedCoreNormalization
open scoped TensorProduct

private theorem normalized_at
    {k Ω A : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [CommRing A] [IsDomain A] [Algebra k A] [IsIntegrallyClosed A]
    [Algebra.FiniteType k A]
    (ι : A →ₐ[k] Ω) (hι : Function.Injective ι)
    (f : Polynomial k →ₐ[k] A) (hf : Function.Injective f)
    (hi : f.toRingHom.IsIntegral) (z : Ω) (hz : ι (f X) = z)
    (ht : Transcendental k z) :
    ∃ (L : IntermediateField (K₀ k z) Ω) (_ : FiniteDimensional (K₀ k z) L)
      (ψ : A ≃ₐ[k] coordRing k z L), ∀ a, ((ψ a : L) : Ω) = ι a := by
  subst z
  exact normalized_of_polynomial ι hι f hf hi ht

private theorem marked_field_generated
    {k Ω A : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A]
    (ι : A →ₐ[k] Ω) (z : Ω) (L : IntermediateField (K₀ k z) Ω)
    [FiniteDimensional (K₀ k z) L]
    (ψ : A ≃ₐ[k] coordRing k z L)
    (hψ : ∀ a, ((ψ a : L) : Ω) = ι a) :
    L.restrictScalars k = IntermediateField.adjoin k (Set.range ι) := by
  let g := ι.comp ψ.symm.toAlgHom
  let f : L →ₐ[k] Ω := L.val.restrictScalars k
  haveI := isFractionRing_coordRing z L
  have hc : RingHom.comp f (algebraMap (coordRing k z L) L) = g.toRingHom := by
    ext b
    change ((b : L) : Ω) = ι (ψ.symm b)
    have h := hψ (ψ.symm b)
    rw [ψ.apply_symm_apply] at h
    exact h
  have h := IsFractionRing.algHom_fieldRange_eq_of_comp_eq (F := k) (f := f) (g := g) hc
  have hf : f.fieldRange = L.restrictScalars k := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hg : (g.range : Set Ω) = Set.range ι := by
    ext x
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨ψ.symm a, ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨ψ a, ?_⟩
      change ι (ψ.symm (ψ a)) = x
      rwa [ψ.symm_apply_apply]
  rw [hf, hg] at h
  exact h

/-- A constructed pair of marked normalizations in one closure. -/
def JointNormalization
    {k K Ω A B : Type u} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra K B]
    (ιg : A →ₐ[k] Ω) (ιl : B →ₐ[K] Ω) (z : Ω) : Prop :=
    ∃ (Lg : IntermediateField (K₀ k z) Ω)
      (_ : FiniteDimensional (K₀ k z) Lg)
      (ψg : A ≃ₐ[k] coordRing k z Lg)
      (Ll : IntermediateField (K₀ K z) Ω)
      (_ : FiniteDimensional (K₀ K z) Ll)
      (ψl : B ≃ₐ[K] coordRing K z Ll),
      (∀ a, ((ψg a : Lg) : Ω) = ιg a) ∧
      (∀ a, ((ψl a : Ll) : Ω) = ιl a) ∧
      Ll = IntermediateField.adjoin (K₀ K z) (Lg : Set Ω)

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

/-- The one auxiliary global normalization parameter, in the SAME source closure.
This is not identified with the native x-coordinate. -/
def sourceParameter (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A) : Ω :=
  coreValue h27 D S w (f X)

theorem completedParameter_eq
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A) :
    completedCoreValue h27 D S w (completedCorePolynomial h27 D S w f X) =
      sourceParameter h27 D S w f := by
  have h := congrArg (fun g : Polynomial Kw →ₐ[Kw] Ω => g X)
    (completedCoreValue_polynomial h27 D S w f)
  change completedCoreValue h27 D S w (completedCorePolynomial h27 D S w f X) =
    completedNormalization h27 D S w f X at h
  apply h.trans
  change completedNormalization h27 D S w f X = coreValue h27 D S w (f X)
  simp only [completedNormalization, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    coe_polyEquivTensor', polyEquivTensor_apply, eval₂_X,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  exact (completedValue_original h27 D S w (f X)).trans
    (coreValue_source h27 D S w (f X)).symm

private theorem completedPolynomial_injective
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A)
    (hf : Function.Injective f) :
    Function.Injective (completedCorePolynomial h27 D S w f) := by
  intro p q hpq
  apply completedNormalization_injective h27 D S w f hf
  have h := congrArg (completedCoreValue h27 D S w) hpq
  change ((completedCoreValue h27 D S w).comp (completedCorePolynomial h27 D S w f)) p =
    ((completedCoreValue h27 D S w).comp (completedCorePolynomial h27 D S w f)) q at h
  rwa [completedCoreValue_polynomial] at h

private theorem completed_range :
    Set.range (completedCoreValue h27 D S w) = Set.range (completedValue h27 D S w) := by
  ext x
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(coreCoordinateBaseChange h27 D S w).symm a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨coreCoordinateBaseChange h27 D S w a, ?_⟩
    simpa only [completedCoreValue, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply] using ha

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- Construct BOTH marked coordinate normalizations with one source parameter.
Their actual normalized local field IS the constants compositum of the actual
global one. No source identification or field equality is supplied as an input. -/
theorem exists_jointCoreNormalization
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A)
    (hf : Function.Injective f) (hi : f.toRingHom.IsIntegral) :
    JointNormalization (coreValue h27 D S w) (completedCoreValue h27 D S w)
      (sourceParameter h27 D S w f) := by
  let z := sourceParameter h27 D S w f
  have hzK : Transcendental Kw z := by
    change Transcendental Kw (coreValue h27 D S w (f X))
    rw [coreValue_source]
    exact originalParameter_transcendental h27 D S w f hf
  have hz : Transcendental (WholeField D) z := hzK.restrictScalars (finiteValue D w).injective
  obtain ⟨Lg, hLg, ψg, hψg⟩ := normalized_at
    (coreValue h27 D S w) (coreValue_injective h27 D S w) f hf hi z rfl hz
  letI := hLg
  obtain ⟨Ll, hLl, ψl, hψl⟩ := normalized_at
    (completedCoreValue h27 D S w) (completedCoreValue_injective h27 D S w)
    (completedCorePolynomial h27 D S w f) (completedPolynomial_injective h27 D S w f hf)
    (completedCorePolynomial_finite h27 D S w f hi).to_isIntegral z
    (completedParameter_eq h27 D S w f) hzK
  letI := hLl
  have hl := marked_field_generated (completedCoreValue h27 D S w) z Ll ψl hψl
  rw [completed_range h27 D S w] at hl
  have hg := GateBCompletedCoreCompositum.completedCoreField_eq h27 D S w z Lg ψg hψg
  have he : Ll = IntermediateField.adjoin (K₀ Kw z) (Lg : Set Ω) := by
    ext x
    change x ∈ Ll.restrictScalars Kw ↔
      x ∈ (IntermediateField.adjoin (K₀ Kw z) (Lg : Set Ω)).restrictScalars Kw
    rw [hl, hg]
  exact ⟨Lg, hLg, ψg, Ll, hLl, ψl, hψg, hψl, he⟩

end Iut.SourceFaithful.GateBJointCoreNormalization
#print axioms Iut.SourceFaithful.GateBJointCoreNormalization.completedParameter_eq
#print axioms Iut.SourceFaithful.GateBJointCoreNormalization.exists_jointCoreNormalization
