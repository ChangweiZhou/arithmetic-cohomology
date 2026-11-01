module

public import RequestProject.Jorgenson.Gluing.OutsideHS
public import RequestProject.Jorgenson.Gluing.UniformGapAbstract

/-!
# (iv): the Hilbert–Schmidt norm of `P(1)` on the fibre, reduced to the outside diagonal (T6)

By the exact splitting `R(μ) = R_out(μ) + 2π · annulusDtNOp ½ μ L` (`nsTwoCircle_R_eq_add_annulus''`)
and the variational mass bound,

  **`fibreForm_hsNorm_P_one_sq_le`**: `‖P(1)‖²_HS ≤ 2 (D_out + 2π D_ann)`

whenever the outside diagonal sum `Σ_k ⟪(R_out(1) − R_out(½)) b_k, b_k⟫ ≤ D_out`, where

  `D_ann = annulusHSConst = (4 Σ_n (½) / (√(min 1 4) w_{n+½}²)).toReal`

is an absolute constant (**independent of `τ` and of the annulus length**, from
`annulusDtNOp_diag_sum_le`). So (iv) on the fibre side is reduced to an `m`-uniform `D_out`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ENNReal Manifold ContDiff
open ArithCoh.Archimedean.AtlasPort

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal

/-- The absolute annulus constant `D_ann`. -/
def annulusHSConst : ℝ :=
  (4 * ∑' n : ℤ, ENNReal.ofReal
    ((1 - 1 / 2) / (Real.sqrt (min 1 (4 * 1)) * traceWeight ((n : ℝ) + 1 / 2) ^ 2))).toReal

theorem annulusHSConst_nonneg : 0 ≤ annulusHSConst := ENNReal.toReal_nonneg

theorem annulus_diag_le_const {L : ℝ} (hL : 0 < L) :
    ∑' k, ENNReal.ofReal ⟪(annulusDtNOp (1 / 2) 1 L - annulusDtNOp (1 / 2) (1 / 2) L)
        (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≤ ENNReal.ofReal annulusHSConst := by
  refine (annulusDtNOp_diag_sum_le (1 / 2) (by norm_num) (by norm_num) hL).trans ?_
  have hne : 4 * ∑' n : ℤ, ENNReal.ofReal
      ((1 - 1 / 2) / (Real.sqrt (min 1 (4 * 1)) * traceWeight ((n : ℝ) + 1 / 2) ^ 2)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) ?_
    have := tsum_annulus_bound_ne_top (τ := 1 / 2) (by norm_num) (by norm_num)
      ((1 - 1 / 2) / Real.sqrt (min 1 (4 * 1)))
    convert this using 3 with n
    rw [div_div]
  rw [annulusHSConst, ENNReal.ofReal_toReal hne]

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

set_option maxHeartbeats 1000000 in
/-- **(iv) on the fibre side, reduced to the outside diagonal**:
`‖P(1)‖²_HS ≤ 2 (D_out + 2π D_ann)`. -/
theorem fibreForm_hsNorm_P_one_sq_le {Dout : ℝ} (hD : 0 ≤ Dout)
    (hout : ∑' k, ENNReal.ofReal
      ⟪((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R 1 -
          (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R (1 / 2)) (twoCircleBasis k),
        twoCircleBasis k⟫_ℝ ≤ ENNReal.ofReal Dout) :
    hsNorm ((plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).P 1) ^ 2 ≤
      2 * (Dout + 2 * π * annulusHSConst) := by
  set F := plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
  set Ro := fun μ => (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ
  set L := Real.log (ρ₂ / ρ₁)
  have hL : 0 < L := annLength_pos τ h₁ h₁₂ h₂
  have hRt := nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    (μ := 1) one_pos
  have hRs := nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    (μ := 1 / 2) (by norm_num)
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hle : ∀ k, ENNReal.ofReal ⟪(F.R 1 - F.R (1 / 2)) (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≤
      ENNReal.ofReal ⟪(Ro 1 - Ro (1 / 2)) (twoCircleBasis k), twoCircleBasis k⟫_ℝ +
        ENNReal.ofReal (2 * π) * ENNReal.ofReal ⟪(annulusDtNOp (1 / 2) 1 L -
          annulusDtNOp (1 / 2) (1 / 2) L) (twoCircleBasis k), twoCircleBasis k⟫_ℝ := fun k => by
    rw [← ENNReal.ofReal_mul hpi]
    refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
    congr 1
    rw [hRt, hRs]
    simp only [Ro, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, inner_sub_left, inner_add_left, real_inner_smul_left]
    ring
  have hsum : ∑' k, ENNReal.ofReal ⟪(F.R 1 - F.R (1 / 2)) (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≤
      ENNReal.ofReal (Dout + 2 * π * annulusHSConst) := by
    refine (ENNReal.tsum_le_tsum hle).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.ofReal_add hD
      (mul_nonneg hpi annulusHSConst_nonneg), ENNReal.ofReal_mul hpi]
    exact add_le_add hout (mul_le_mul_right (annulus_diag_le_const hL) _)
  have h := hsNorm_P_sq_le_of_diag F (s := 1 / 2) (t := 1) (by norm_num) (by norm_num)
    twoCircleBasis (by positivity [annulusHSConst_nonneg]) hsum
  have e : (Dout + 2 * π * annulusHSConst) / (1 - 1 / 2) = 2 * (Dout + 2 * π * annulusHSConst) := by
    ring
  rwa [e] at h

end ArithCoh.Jorgenson.Gluing.UniformGap
