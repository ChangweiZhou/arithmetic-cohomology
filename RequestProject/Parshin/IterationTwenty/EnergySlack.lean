import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Conditional exact elimination, with each analytic/geometric identity visible.
No actual Arakelov energy, bosonization constant or modular metric is postulated. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationTwenty

/-- Correct scalar mean when R=2K, conditional on Gauss--Bonnet. -/
theorem scalar_mean {totalK totalR mean area chi : ℝ}
    (hGB : totalK=2*Real.pi*chi)
    (hscalar : totalR=2*totalK) (hmean : mean=totalR/area) :
    mean=4*Real.pi*chi/area := by rw [hmean,hscalar,hGB];ring

theorem genus_three_scalar_mean :
    4*Real.pi*(-4)/(8*Real.pi)=(-2:ℝ) ∧
    8*Real.pi*(-4)/(8*Real.pi)=(-4:ℝ) := by
  constructor <;> field_simp [Real.pi_ne_zero] <;> ring

/-- Under the normalized-flow area variation, the corrected mean preserves area. -/
theorem normalized_area_preservation {area totalR mean areaDerivative : ℝ}
    (harea : area≠0) (hmean : mean=totalR/area)
    (hvariation : areaDerivative=mean*area-totalR) : areaDerivative=0 := by
  rw [hvariation,hmean,div_mul_cancel₀ _ harea,sub_self]

/-- With genus-three Gauss--Bonnet, the printed factor 8 does not preserve area. -/
theorem printed_mean_area_error {area mean areaDerivative : ℝ} (harea : area≠0)
    (hmean : mean=8*Real.pi*(-4)/area)
    (hvariation : areaDerivative=mean*area-4*Real.pi*(-4)) :
    areaDerivative= -16*Real.pi ∧ areaDerivative≠0 := by
  have he : areaDerivative= -16*Real.pi := by
    rw [hvariation,hmean,div_mul_cancel₀ _ harea]
    ring
  refine ⟨he,?_⟩
  rw [he]
  exact mul_ne_zero (by norm_num) Real.pi_ne_zero

/-- D1 cancels exactly; the energy and Jensen terms have negative signs. -/
theorem energy_slack_identity {W D D0 D1 H M delta c Dar Dhyp loga K E J : ℝ}
    (hboundary : D=D0+D1)
    (hHorikawa : W=D0/3+3*D1+4*H/3+12*Real.log (2*Real.pi)-delta-2*M/3)
    (hBosonization : delta=c-6*Dar)
    (hPolyakov : Dar=Dhyp+2*loga/3-K)
    (hEnergy : K=E/(48*Real.pi)+2*J/3) :
    W-3*D=4*(H-2*D0)/3+6*Dhyp+4*loga-2*M/3+
      12*Real.log (2*Real.pi)-c-E/(8*Real.pi)-4*J := by
  rw [hboundary,hHorikawa,hBosonization,hPolyakov,hEnergy]
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- Favorable energy signs alone give this bound, not a global height estimate. -/
theorem energy_slack_upper {W D D0 D1 H M delta c Dar Dhyp loga K E J : ℝ}
    (hboundary : D=D0+D1)
    (hHorikawa : W=D0/3+3*D1+4*H/3+12*Real.log (2*Real.pi)-delta-2*M/3)
    (hBosonization : delta=c-6*Dar)
    (hPolyakov : Dar=Dhyp+2*loga/3-K)
    (hEnergy : K=E/(48*Real.pi)+2*J/3)
    (hE : 0≤E) (hJ : 0≤J) :
    W-3*D≤4*(H-2*D0)/3+6*Dhyp+4*loga-2*M/3+
      12*Real.log (2*Real.pi)-c := by
  rw [energy_slack_identity hboundary hHorikawa hBosonization hPolyakov hEnergy]
  have := div_nonneg hE (by positivity : 0≤8*Real.pi)
  linarith

end ArithCoh.Parshin.IterationTwenty
