module

public import RequestProject.Jorgenson.Gluing.ConvergenceModeBlock
public import RequestProject.Jorgenson.Gluing.ConvergenceTrace
public import RequestProject.Jorgenson.Gluing.CollarDtNDensityMod

/-!
# T6, part 5: the `R`-difference of the pair from the splittings

* `norm_R_sub_conjL_le` (abstract): if `R_f = R_out + 2π N_ann`, the capped `R_c` splits as
  `U (R_c − N_cap) U⁻¹ = R_out` (**the `X°` isometry: the outside pieces coincide**), and
  `N_ref` is any reference, then
  `‖R_f − U R_c U⁻¹‖ ≤ 2π ‖N_ann − N_ref‖₁ + ‖2π N_ref − U N_cap U⁻¹‖`.
* **`nsFibre_R_sub_halfCyl`** (concrete, unconditional): on the flat-neck NS fibre cut at
  `ρ₁ < ρ₂` with `ℓ = log(ρ₂/ρ₁) ≥ 2`,
  `R_fib(μ) − (R_out(μ) + 2π · modeBlockOp (halfCylEntry ½ μ))` is nuclear with trace norm
  `≤ 2π · 16 e^{−ℓ/2}` (`nsTwoCircle_R_eq_add_annulus''` and
  `traceNorm_annulusDtNOp_sub_halfCyl_le`); `nsFibre_R_sub_halfCyl_decay`: `≤ 2π · 16 (1 + √(4μ))
  e^{−ℓ/4} e^{−√(4μ) ℓ/2}` for `ℓ ≥ 4`.
* **`nsFibre_norm_R_sub_conjL_le`**: hence, for any capped form whose `R` splits off the same
  outside piece (hypothesis `hX`, the `X°` isometry, with an inner cap DtN `N_cap`), the `a` of
  `PairComparison`: `‖R_fib − U R_cap U⁻¹‖ ≤ 2π · 16 e^{−ℓ/2} + ‖2π N_ref − U N_cap U⁻¹‖`.

Choice of cut radii for the pair: `ρ₂ = r₀` (the cap cut radius) and `ρ₁ = |τ|/r₀` (the image of
`|w| = r₀` under `z = τ/w`), so `ℓ = log(r₀²/|τ|) → ∞`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.CollarDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Convergence

/-! ### Abstract -/

section Abstract

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- **The `R`-difference from the splittings.** -/
theorem norm_R_sub_conjL_le (U : B ≃ₗᵢ[ℝ] B) {Rf Rc Rout Ncap Nann Nref : B →L[ℝ] B}
    (hf : Rf = Rout + (2 * π) • Nann) (hX : conjL U (Rc - Ncap) = Rout)
    (hN : IsNuclear (Nann - Nref)) :
    ‖Rf - conjL U Rc‖ ≤ 2 * π * traceNorm (Nann - Nref) + ‖(2 * π) • Nref - conjL U Ncap‖ := by
  have e : Rf - conjL U Rc = (2 * π) • (Nann - Nref) + ((2 * π) • Nref - conjL U Ncap) := by
    rw [hf, ← hX, conjL_sub, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  exact mul_le_mul_of_nonneg_left hN.opNorm_le_traceNorm Real.two_pi_pos.le

/-- Trace-norm form of the splitting against a reference. -/
theorem traceNorm_split_sub_le {Rf Rout Nann Nref : B →L[ℝ] B}
    (hf : Rf = Rout + (2 * π) • Nann) (hN : IsNuclear (Nann - Nref)) {c : ℝ}
    (hT : traceNorm (Nann - Nref) ≤ c) :
    IsNuclear (Rf - (Rout + (2 * π) • Nref)) ∧
      traceNorm (Rf - (Rout + (2 * π) • Nref)) ≤ 2 * π * c := by
  have e : Rf - (Rout + (2 * π) • Nref) = (2 * π) • (Nann - Nref) := by
    rw [hf, add_sub_add_left_eq_sub, smul_sub]
  rw [e, traceNorm_smul, abs_of_pos Real.two_pi_pos]
  exact ⟨hN.smul _, mul_le_mul_of_nonneg_left hT Real.two_pi_pos.le⟩

end Abstract

/-! ### The NS fibre -/

section NS

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The NS fibre `R` against outside + half-cylinder, in trace norm.** -/
theorem nsFibre_R_sub_halfCyl {μ : ℝ} (hμ : 0 < μ) (hℓ : 2 ≤ Real.log (ρ₂ / ρ₁)) :
    IsNuclear ((plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).R μ -
      ((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ +
        (2 * π) • modeBlockOp (halfCylEntry (1 / 2) μ))) ∧
    traceNorm ((plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).R μ -
      ((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ +
        (2 * π) • modeBlockOp (halfCylEntry (1 / 2) μ))) ≤
      2 * π * (16 * Real.exp (-(Real.log (ρ₂ / ρ₁) / 2))) := by
  obtain ⟨hN, hT⟩ := traceNorm_annulusDtNOp_sub_halfCyl_le hμ hℓ
  exact traceNorm_split_sub_le
    (nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hμ) hN hT

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The decaying version, `ℓ ≥ 4`. -/
theorem nsFibre_R_sub_halfCyl_decay {μ : ℝ} (hμ : 0 < μ) (hℓ : 4 ≤ Real.log (ρ₂ / ρ₁)) :
    traceNorm ((plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).R μ -
      ((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ +
        (2 * π) • modeBlockOp (halfCylEntry (1 / 2) μ))) ≤
      2 * π * (16 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(Real.log (ρ₂ / ρ₁) / 4)) *
        Real.exp (-(Real.sqrt (4 * μ) * Real.log (ρ₂ / ρ₁) / 2)))) := by
  have hℓ2 : 2 ≤ Real.log (ρ₂ / ρ₁) := by linarith
  exact (traceNorm_split_sub_le
    (nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hμ)
    (traceNorm_annulusDtNOp_sub_halfCyl_le hμ hℓ2).1
    (traceNorm_annulusDtNOp_sub_halfCyl_le_decay hμ hℓ)).2

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The `a` of `PairComparison` on the NS fibre side.** For a capped boundary operator `Rc`
splitting off the fibre's outside piece (`hX`, the `X°` isometry) with inner cap DtN `Ncap`:
`‖R_fib(μ) − U R_c U⁻¹‖ ≤ 2π · 16 e^{−ℓ/2} + ‖2π N_ref − U N_cap U⁻¹‖`,
`N_ref = modeBlockOp (halfCylEntry ½ μ)`. -/
theorem nsFibre_norm_R_sub_conjL_le {μ : ℝ} (hμ : 0 < μ) (hℓ : 2 ≤ Real.log (ρ₂ / ρ₁))
    (U : CollarDtN.TwoCircleTraceSpace ≃ₗᵢ[ℝ] CollarDtN.TwoCircleTraceSpace)
    {Rc Ncap : CollarDtN.TwoCircleTraceSpace →L[ℝ] CollarDtN.TwoCircleTraceSpace}
    (hX : conjL U (Rc - Ncap) = (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ) :
    ‖(plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).R μ - conjL U Rc‖ ≤
      2 * π * (16 * Real.exp (-(Real.log (ρ₂ / ρ₁) / 2))) +
        ‖(2 * π) • modeBlockOp (halfCylEntry (1 / 2) μ) - conjL U Ncap‖ := by
  obtain ⟨hN, hT⟩ := traceNorm_annulusDtNOp_sub_halfCyl_le hμ hℓ
  refine (norm_R_sub_conjL_le U
    (nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hμ) hX hN).trans
    (add_le_add (mul_le_mul_of_nonneg_left hT Real.two_pi_pos.le) le_rfl)

end NS

end ArithCoh.Jorgenson.Gluing.Convergence
