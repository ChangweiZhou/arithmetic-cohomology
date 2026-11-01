module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatTraceAsymptotic
public import RequestProject.Jorgenson.Surface.AtlasPort.MinimalHeatZetaInterface

/-! The actual complex trace expansion supplies the minimal real heat/zeta
interface by taking real parts. No reality condition on the intermediate
coefficient integrals is needed. This source remains gated on the genuine
original trace-asymptotic producer imported above. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace


namespace ArithCoh.Archimedean.AtlasPort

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

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "area" => complexFibrePartitionHeatAreaIntegral 𝔛 P A
local notation "areaLog" => complexFibrePartitionHeatAreaLogIntegral 𝔛 P A
local notation "lineLog" => complexFibrePartitionHeatLineLogIntegral 𝔛 P H

def complexFibreIntegratedHeatTwoTermExpansion : HeatZetaBridge.TwoTermExpansion eigenvalue := by
  let h := exists_complexFibreIntegratedHeatTraceAsymptotic 𝔛 P A H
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
    (complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H).leading =
      (area).re / Real.pi := rfl

@[simp] theorem complexFibreIntegratedHeatTwoTermExpansion_constantTerm :
    (complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H).constantTerm =
      -(areaLog).re / (24*Real.pi) - (lineLog).re / (8*Real.pi) := rfl

@[simp] theorem complexFibreIntegratedHeatTwoTermExpansion_exponent :
    (complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H).exponent =
      1 / (2 : ℝ) := rfl

end ArithCoh.Archimedean.AtlasPort