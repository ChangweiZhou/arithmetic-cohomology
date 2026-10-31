module

public import RequestProject.Archimedean.ComplexFibreUnitCorrectedHolomorphicForms
public import RequestProject.Archimedean.ComplexFibreComplementaryInverseMetric
public import RequestProject.Archimedean.ComplexFibreScalarFormPairing

/-!
# Actual scalar forms obtained by conjugating holomorphic one-forms

The existing inverse-metric reconstruction supplies the original smooth
line form. The canonical unit comparison then gives an actual coherent
scalar (0,1)-form. Its coefficient is proved to be exactly the conjugate
of the corrected holomorphic differential coefficient. Only the canonical
unit metric occurs internally; no area, partition, or metric is supplied.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "u" => complexFibreCanonicalUnitCoefficient C σ hSmooth

local instance holomorphicFormConjugationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

private theorem unit_inverse_metric_cancel (v t a : ℂ) (hv : v ≠ 0)
    (ha : v * a = conj t / (((Complex.normSq v)⁻¹ : ℝ) : ℂ)) :
    a = conj (v * t) := by
  apply mul_left_cancel₀ hv
  rw [ha, Complex.ofReal_inv, div_inv_eq_mul, Complex.normSq_eq_conj_mul_self, map_mul]
  ring

/-- The actual inverse-metric smooth reconstruction, followed by the
inverse of the canonical unit-line/scalar-form equivalence. -/
def complexFibreComplementaryUnitConjugate :
    ComplexFibreComplementaryHolomorphicSections C σ hSmooth O →ₗ⋆[ℂ]
      complexFibreCoherentSmooth01Submodule C σ hSmooth :=
  (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth).symm.toLinearMap.comp
    (complexFibreComplementaryInverseMetricFormMap C σ hSmooth O
      (complexFibreCanonicalUnitMetric C σ hSmooth))

/-- Every original scalar coefficient is the conjugate of the genuine
unit-corrected holomorphic coefficient, including zero extensions. -/
theorem complexFibreComplementaryUnitConjugate_coefficient
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O)
    (i : I) (z : ℂ) :
    complexFibreOriginalScalarFormCoefficient C σ hSmooth
      (complexFibreComplementaryUnitConjugate C σ hSmooth t) i z =
        conj (u i z * t.val i z) := by
  classical
  by_cases hz : z ∈ (φ i).target
  · have H := complexFibreOriginalFormCoefficient_scalar C σ hSmooth
      (complexFibreComplementaryUnitConjugate C σ hSmooth t) i z
    change complexFibreOriginalFormCoefficient C σ hSmooth O
        ((complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth)
          ((complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth).symm
            (complexFibreComplementaryInverseMetricForm C σ hSmooth O
              (complexFibreCanonicalUnitMetric C σ hSmooth) t))) i z = _ at H
    rw [LinearEquiv.apply_symm_apply,
      complexFibreComplementaryInverseMetricForm_coefficient] at H
    exact unit_inverse_metric_cancel (u i z) (t.val i z) _
      (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz) H.symm
  · rw [complexFibreOriginalScalarFormCoefficient, dif_neg hz,
      t.property.2.2 i z hz, mul_zero, map_zero]

/-- Conjugation on the actual holomorphic one-form carrier, with values
in the already constructed coherent smooth scalar (0,1)-forms. -/
def complexFibreHolomorphicOneFormConjugate :
    ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ⋆[ℂ]
      complexFibreCoherentSmooth01Submodule C σ hSmooth :=
  (complexFibreComplementaryUnitConjugate C σ hSmooth).comp
    (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm.toLinearMap

theorem complexFibreHolomorphicOneFormConjugate_coefficient
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (i : I) (z : ℂ) :
    complexFibreOriginalScalarFormCoefficient C σ hSmooth
      (complexFibreHolomorphicOneFormConjugate C σ hSmooth ω) i z =
        conj (ω.val i z) := by
  change complexFibreOriginalScalarFormCoefficient C σ hSmooth
    (complexFibreComplementaryUnitConjugate C σ hSmooth
      ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω)) i z = _
  rw [complexFibreComplementaryUnitConjugate_coefficient]
  have H := congrArg
    (fun t : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth => t.val i z)
    ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).apply_symm_apply ω)
  change u i z *
    ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω).val i z =
      ω.val i z at H
  rw [H]

theorem complexFibreHolomorphicOneFormConjugate_injective :
    Function.Injective (complexFibreHolomorphicOneFormConjugate C σ hSmooth) := by
  intro ω ψ h
  apply Subtype.ext
  funext i z
  have H := congrArg
    (fun η : complexFibreCoherentSmooth01Submodule C σ hSmooth =>
      complexFibreOriginalScalarFormCoefficient C σ hSmooth η i z) h
  dsimp only at H
  rw [complexFibreHolomorphicOneFormConjugate_coefficient,
    complexFibreHolomorphicOneFormConjugate_coefficient] at H
  have H' := congrArg conj H
  simpa only [Complex.conj_conj] using H'

end ArithCoh.Archimedean
