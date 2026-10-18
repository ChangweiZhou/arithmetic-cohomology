import RequestProject.Archimedean.ComplexFibreOriginalSymmetricChartDiagonal
import RequestProject.Archimedean.AffineSectionPresentation
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Finite original invariant quotient chart (not just integral)

The previous source constructs the actual original affine algebra
 A_U = Γ(U ×_(Spec ℂ) U, O),
and its genuine factor-swap ℂ-algebra involution τ_U.

The fixed subalgebra S_U=A_U^{τ_U} was previously proved to make
A_U integral. Finiteness requires a separate NON-CIRCULAR argument:

  U is an actual affine open of the original smooth complex curve;
  its base-changed ordered square U×U is of finite type over ℂ;
  hence A_U is finitely generated as a ℂ-algebra.
  Because ℂ lies in S_U, A_U is also finitely generated as an
  S_U-algebra. Integral + finite type => module finite.
  Therefore Spec A_U → Spec S_U is a true FINITE scheme map.

This is not yet finite-flat of rank two on original arbitrary
genus curves (the affine quotient ring A_U over S_U generally
has no globally free rank-two basis). It does not construct an
effective quotient gluing from the cover or descend the original
universal divisor. Its usefulness is closing the finite-map
prerequisite locally WITHOUT a polynomial-coordinate assumption.

Source-only; no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

universe u v

variable {k : Type u} {A : Type v}
  [CommRing k] [CommRing A] [Algebra k A]

/-- An actual involutive fixed-ring extension of a finitely
generated algebra is finite as a MODULE, not just integral.
The proof uses the explicit monic quadratic relation and
Mathlib's finite type + integral theorem. -/
theorem originalInvolutiveFixedSubalgebra_moduleFinite_of_finiteType
    (τ : A ≃ₐ[k] A) (hτ : ∀ x : A, τ (τ x) = x)
    [Algebra.FiniteType k A] :
    Module.Finite (originalInvolutiveFixedSubalgebra τ) A := by
  let S := originalInvolutiveFixedSubalgebra τ
  letI : Algebra S A := inferInstance
  letI : Algebra.IsIntegral S A :=
    originalInvolutiveFixedSubalgebra_isIntegral τ hτ
  letI : Algebra.FiniteType S A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k S A
  exact Algebra.IsIntegral.finite

/-- For a finitely generated commutative algebra and a genuine
involution, the ACTUAL invariant Spec morphism is FINITE.
No claim of rank-two free quotient is made. -/
theorem originalInvolutiveAffineQuotientMap_isFinite_of_finiteType
    (τ : A ≃ₐ[k] A) (hτ : ∀ x : A, τ (τ x) = x)
    [Algebra.FiniteType k A] :
    IsFinite (originalInvolutiveAffineQuotientMap τ) := by
  let S := originalInvolutiveFixedSubalgebra τ
  letI : Algebra S A := inferInstance
  letI : Module.Finite S A :=
    originalInvolutiveFixedSubalgebra_moduleFinite_of_finiteType τ hτ
  refine (IsFinite.SpecMap_iff _).mpr ?_
  change (algebraMap S A).Finite
  exact RingHom.finite_algebraMap.mpr inferInstance

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- Finite type of the ACTUAL U×U coordinate ring: derived
from smoothness of the ORIGINAL complex curve and its genuine
affine base-change projection, not from a fake ℂ[x,y] model. -/
theorem complexFibreOriginalSymmetricOrderedChartRing_finiteType
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    Algebra.FiniteType ℂ
      (complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
  let X := complexFibreOriginalSymmetricChartCurve C σ U
  let fU := complexFibreOriginalSymmetricChartCurveToBase C σ U
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  let fB := complexFibreOriginalSymmetricOrderedChartToBase C σ U
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : Smooth (complexFibreMap C σ) :=
    SmoothOfRelativeDimension.smooth 1 (complexFibreMap C σ)
  letI : LocallyOfFiniteType (complexFibreMap C σ) := inferInstance
  letI : IsOpenImmersion
      (complexFibreOriginalSymmetricChartCurveInclusion C σ U) := by
    unfold complexFibreOriginalSymmetricChartCurveInclusion
    infer_instance
  letI : LocallyOfFiniteType fU := by
    dsimp only [fU]
    unfold complexFibreOriginalSymmetricChartCurveToBase
    infer_instance
  letI : LocallyOfFiniteType
      (complexFibreOriginalSymmetricOrderedChartFirst C σ U) := by
    unfold complexFibreOriginalSymmetricOrderedChartFirst
    infer_instance
  letI : LocallyOfFiniteType fB := by
    dsimp only [fB]
    unfold complexFibreOriginalSymmetricOrderedChartToBase
    infer_instance
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  haveI : Algebra.FinitePresentation ℂ Γ(B, ⊤) :=
    affineSection_finitePresentation fB (isAffineOpen_top B)
  infer_instance

/-- Genuine original genus-g chart finite quotient candidate:
the same real affine algebra and real morphism from iteration 14,
now finite after using original curve smoothness/finiteness.
This is a finite map of schemes, not yet a global quotient or
a rank-two free morphism. -/
theorem complexFibreOriginalSymmetricOrderedChartInvariantSpecMap_isFinite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    IsFinite
      (complexFibreOriginalSymmetricOrderedChartInvariantSpecMap C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : Algebra.FiniteType ℂ
      (complexFibreOriginalSymmetricOrderedChartRing C σ U) :=
    complexFibreOriginalSymmetricOrderedChartRing_finiteType C σ U hSmooth
  exact originalInvolutiveAffineQuotientMap_isFinite_of_finiteType
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (complexFibreOriginalSymmetricOrderedChartRingSwap_involutive C σ U)

end ArithCoh.Archimedean
