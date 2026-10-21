import FaltingsOriginalDeterminantScalarActionCheck
import FaltingsOriginalUnitConstants
import FaltingsOriginalGenericGenus03
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-! Exact RR seed consumer on original pointLambda. The three imported
mathematical owners have already passed source checks. This composed consumer
is source-only until its own receipt. No Euler/genus/metric-scaling premise. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology

namespace ArithCoh.Faltings.RiemannRochConstruction

local macro "originalScalarIso_determinant_norm" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalDeterminantScalarActionCheck
    `ArithCoh.Faltings.RiemannRochConstruction.originalScalarIso_determinant_norm)

private def originalMetricExpUnit (t : ℝ) : ℂˣ :=
  Units.mk0 (↑(Real.exp (-t)) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-t)))

private theorem originalMetricExpUnit_norm (t : ℝ) :
    ‖(originalMetricExpUnit t : ℂ)‖ = Real.exp (-t) := by
  exact Complex.norm_of_nonneg (Real.exp_pos (-t)).le

private theorem originalArithmeticUnitDeterminant_generic_exp_action
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C))
    (ν : pointLambda C σ
      (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν : ∀ (z : ℂ) x, ν (z • x) = ‖z‖ * ν x)
    (t : ℝ)
    (x : pointLambda C σ
      (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) :
    ν (determinantEquiv (baseHom (complexFibreMap C σ))
        (originalScalarIso (baseHom (complexFibreMap C σ))
          (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))
          (originalMetricExpUnit t)) x) =
      Real.exp (-t * (1 - (Module.finrank K
        (HR (baseHom (genericFibreMap C))
          (SheafOfModules.unit (genericFibre C).ringCatSheaf) 1) : ℝ))) * ν x := by
  rw [originalScalarIso_determinant_norm (baseHom (complexFibreMap C σ))
    (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) ν hν,
    originalMetricExpUnit_norm,
    originalArithmeticUnitComplexH0_finrank C σ hSmooth hGI,
    originalArithmeticUnitComplexH1_finrank C σ, pow_one,
    ← Real.exp_nat_mul, ← Real.exp_sub]
  congr 2
  ring

#print axioms originalArithmeticUnitDeterminant_generic_exp_action
end ArithCoh.Faltings.RiemannRochConstruction
