module

public import RequestProject.Archimedean.ComplexFibreIntegratedHeatTraceAsymptotic
public import RequestProject.Archimedean.ComplexFibreMinimalHeatZetaInterface

/-! The actual complex trace expansion supplies the minimal real heat/zeta
interface by taking real parts. No reality condition on the intermediate
coefficient integrals is needed. This source remains gated on the genuine
original trace-asymptotic producer imported above. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

theorem real_twoTerm_bound_of_complex {theta t B : ℝ} {a b c : ℂ}
    (h : ‖(theta : ℂ) -
      (a / ((Real.pi*t : ℝ) : ℂ) - b / ((24*Real.pi : ℝ) : ℂ) -
        c / ((8*Real.pi : ℝ) : ℂ))‖ ≤ B * Real.sqrt t) :
    |theta - (a.re / Real.pi) / t -
      (-b.re / (24*Real.pi) - c.re / (8*Real.pi))| ≤ B * t ^ (1 / (2 : ℝ)) := by
  have hr := (Complex.abs_re_le_norm ((theta : ℂ) -
    (a / ((Real.pi*t : ℝ) : ℂ) - b / ((24*Real.pi : ℝ) : ℂ) -
      c / ((8*Real.pi : ℝ) : ℂ)))).trans h
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.div_ofReal_re] at hr
  have heq : theta - (a.re / (Real.pi*t) - b.re / (24*Real.pi) - c.re / (8*Real.pi)) =
      theta - (a.re / Real.pi) / t - (-b.re / (24*Real.pi) - c.re / (8*Real.pi)) := by
    rw [div_div]
    ring
  rw [heq,Real.sqrt_eq_rpow] at hr
  exact hr

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedHeatTwoTermPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "area" => complexFibrePartitionHeatAreaIntegral C σ hSmooth L P A
local notation "areaLog" => complexFibrePartitionHeatAreaLogIntegral C σ hSmooth L P A
local notation "lineLog" => complexFibrePartitionHeatLineLogIntegral C σ hSmooth L P H

def complexFibreIntegratedHeatTwoTermExpansion : HeatZetaBridge.TwoTermExpansion eigenvalue := by
  let h := exists_complexFibreIntegratedHeatTraceAsymptotic C σ hSmooth L P A H
  let τ := h.choose
  let hb := h.choose_spec.2.2
  let B := hb.choose
  refine {
    leading := (area).re / Real.pi
    constantTerm := -(areaLog).re / (24*Real.pi) - (lineLog).re / (8*Real.pi)
    exponent := 1 / (2 : ℝ)
    exponent_pos := by norm_num
    time := τ
    time_pos := h.choose_spec.1
    errorConstant := B
    errorConstant_nonneg := hb.choose_spec.1
    remainder := ?_ }
  intro t ht htτ
  exact real_twoTerm_bound_of_complex (hb.choose_spec.2 t ht htτ)

@[simp] theorem complexFibreIntegratedHeatTwoTermExpansion_leading :
    (complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H).leading =
      (area).re / Real.pi := rfl

@[simp] theorem complexFibreIntegratedHeatTwoTermExpansion_constantTerm :
    (complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H).constantTerm =
      -(areaLog).re / (24*Real.pi) - (lineLog).re / (8*Real.pi) := rfl

@[simp] theorem complexFibreIntegratedHeatTwoTermExpansion_exponent :
    (complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H).exponent =
      1 / (2 : ℝ) := rfl

end ArithCoh.Archimedean
