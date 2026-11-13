module

public import RequestProject.Jorgenson.Gluing.GluingAssemblyMatched
public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsDomination

/-!
# Gluing assembly, part 4: the double-difference limit `hdd` of one pair

For a pair of surfaces with common plumbing parameters `τ_m → 0`, cap lengths `L_m → ∞` and a
fixed cap cut radius `r₀ ∈ (0, ¼)`, the four Krein forms are taken at the **matched radii**
(fibre cut `ρ₁ = |τ_m|/r₀`, `ρ₂ = r₀`; capped cut `r₀`). Then:

* `hδ` (Dirichlet cancellation, T5) is **discharged** for every choice of the four spectral inputs:
  `hδ_nsFibres_matched'` (all capped densities discharged) with the exterior isometries
  `matched_IX` (exterior transfer, T5/T6);
* `PairComparison` (T6) is `matched_pairComparison` (`a` from the cap/annulus mode comparison,
  `b` from the cap Robin derivative bounds, `hX` from the exterior transfer), with `m`-independent
  `K₀ = uniformK δ₀ 1 Γ`, `M₀ = uniformM δ₀ Pi₀`;
* `hdom`: an explicit integrable majorant `C (1 + λ^{-1/2}) (1 + √λ) e^{−2√λ}`;
* `hlim`: `capPairA ℓ_m T_m λ → 0`, `derivDecay ℓ_m T_m D λ → 0`
  (`ℓ_m = log(r₀²/|τ_m|) → ∞`, `T_m = capCutLength L_m r₀ → ∞`);
* `hlead`, `hconst` (T7) are already removed by `matchedPair_hdd_of_comparison_noCoeff`.

**`matchedPair_hdd_core`**: the limit from `∀ m` versions of the remaining analytic inputs.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real InnerProductSpace
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.ExteriorTransfer ArithCoh.Jorgenson.Gluing.CapRobinDeriv
open ArithCoh.Jorgenson.Gluing.CapModeExist ArithCoh.Jorgenson.Gluing.UniformGap
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Archimedean.HeatZetaBridge

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.GluingAssembly

/-! ### The dominating profile -/

/-- `(1 + √(4λ)) e^{−√(4λ)} ≤ 2 (1 + λ^{−1/2}) (1 + √λ) e^{−2√λ}`. -/
theorem sqrtProfile_le {lam : ℝ} (hlam : 0 < lam) :
    (1 + Real.sqrt (4 * lam)) * Real.exp (-Real.sqrt (4 * lam)) ≤
      2 * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) * Real.exp (-(2 * Real.sqrt lam)) := by
  have h4 : Real.sqrt (4 * lam) = 2 * Real.sqrt lam := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h4]
  have hs := Real.sqrt_nonneg lam
  have hr : 0 ≤ lam ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hlam.le _
  have he := Real.exp_pos (-(2 * Real.sqrt lam))
  have : 1 + 2 * Real.sqrt lam ≤ 2 * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) := by
    nlinarith
  exact mul_le_mul_of_nonneg_right this he.le

/-- `capPairA ℓ T λ ≤ 64π (1 + √(4λ)) e^{−√(4λ)}` for `ℓ ≥ 8`, `T ≥ 4`. -/
theorem capPairA_le_profile {ℓ T lam : ℝ} (hℓ : 8 ≤ ℓ) (hT : 4 ≤ T) :
    capPairA ℓ T lam ≤
      64 * π * ((1 + Real.sqrt (4 * lam)) * Real.exp (-Real.sqrt (4 * lam))) := by
  set r := Real.sqrt (4 * lam)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have e1 : Real.exp (-(ℓ / 4)) * Real.exp (-(r * ℓ / 2)) ≤ Real.exp (-r) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (-(T / 2)) * Real.exp (-(r * T)) ≤ Real.exp (-r) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  unfold capPairA
  have hp : 0 ≤ 1 + r := by linarith
  have := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hp
  have hπ := Real.pi_pos
  nlinarith

theorem derivDecay_nonneg (L T lam : ℝ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ derivDecay L T D lam := by
  unfold derivDecay
  have := Real.sqrt_nonneg (4 * lam)
  have hπ := Real.pi_pos
  positivity

theorem uniformK_nonneg {δ₀ Γ : ℝ} (hδ₀ : 0 < δ₀) : 0 ≤ uniformK δ₀ 1 Γ := by
  unfold uniformK; positivity

theorem uniformM_nonneg (δ₀ Pi₀ : ℝ) : 0 ≤ uniformM δ₀ Pi₀ := by
  unfold uniformM; positivity

/-- `ℓ_m = log(r₀/(|τ_m|/r₀)) → ∞` when `τ_m → 0`. -/
theorem tendsto_matched_length {τ : ℕ → Parameter} (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0))
    {r₀ : ℝ} (hr : 0 < r₀) :
    Tendsto (fun m => Real.log (r₀ / (‖(τ m).value‖ / r₀))) atTop atTop := by
  have h0 : Tendsto (fun m => ‖(τ m).value‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · simpa using hτ.norm
    · exact norm_pos_iff.2 (τ m).nonzero
  have hinv := (tendsto_inv_nhdsGT_zero.comp h0).atTop_mul_const (mul_pos hr hr)
  refine Real.tendsto_log_atTop.comp (hinv.congr fun m => ?_)
  simp only [Function.comp_apply]
  have hτ' : 0 < ‖(τ m).value‖ := norm_pos_iff.2 (τ m).nonzero
  field_simp

theorem tendsto_capRadius : Tendsto capRadius atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℝ => -L / 2) atTop atBot := by
    have := (tendsto_neg_atTop_atBot (G := ℝ)).atBot_div_const (by norm_num : (0 : ℝ) < 2)
    simpa [neg_div] using this
  have := (Real.tendsto_exp_atBot.comp h).div_const 4
  simpa [capRadius, Function.comp_def] using this

/-! ### The limit `hdd` -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (P₁ : SpinAtlas S₁) (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first)
  (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (P₀ : SpinAtlas S₀) (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first)
  (he₂₀ : S₀.chart e₂₀ = B₀.second)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The double-difference limit `hdd` at the matched radii, from `∀ m` analytic inputs.**
Discharged: `hδ` (Dirichlet cancellation with the exterior isometries), the DtN comparison
`PairComparison` (exterior transfer `hX`, annulus/cap mode bounds, cap Robin derivative bounds),
`hdom`, `hlim`, `hlead`, `hconst`. Inputs: `h⁰ = 0` (`hZ`, `hbase`), the cap-pair DtN
identification `hN`, a common gap `δ₀`, trace bound `Γ`, HS bound `Pi₀`, and the length
conditions `ℓ_m ≥ 8`, `T_m ≥ 4`, `ℓ_m, T_m → ∞`. -/
theorem matchedPair_hdd_core (τ : ℕ → Parameter) (Lcap : ℕ → ℝ) {r₀ : ℝ} (h₂ : r₀ < 1 / 4)
    (hρ₁ : ∀ m, 4 * ‖(τ m).value‖ < ‖(τ m).value‖ / r₀)
    (hρ₁₂ : ∀ m, ‖(τ m).value‖ / r₀ < r₀)
    (hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap m) < r₀)
    (hZ₁ : ∀ᶠ m in atTop, FibreSpinNoHarmonic B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁)
    (hZ₀ : ∀ᶠ m in atTop, FibreSpinNoHarmonic B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀)
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (hN₁ : ∀ m μ, 0 < μ →
      (matchedCapPair B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap m) (hr₁ m) h₂ (hr₁ m) h₂
          (spinAnalyticPartition P₁)).R μ =
        capInnerDtN (capCutLength (Lcap m) r₀) μ (capRobin (capRadius_pos (Lcap m)) μ)
          (capRobin (capRadius_pos (Lcap m)) μ))
    (hN₀ : ∀ m μ, 0 < μ →
      (matchedCapPair B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap m) (hr₁ m) h₂ (hr₁ m) h₂
          (spinAnalyticPartition P₀)).R μ =
        capInnerDtN (capCutLength (Lcap m) r₀) μ (capRobin (capRadius_pos (Lcap m)) μ)
          (capRobin (capRadius_pos (Lcap m)) μ))
    {δ₀ Γ Pi₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hgf₁ : ∀ m u, δ₀ * ‖(fibreForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m)
        (hρ₁₂ m) h₂).ι u‖ ^ 2 ≤
      (fibreForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m) (hρ₁₂ m) h₂).q u u)
    (hgf₀ : ∀ m u, δ₀ * ‖(fibreForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m)
        (hρ₁₂ m) h₂).ι u‖ ^ 2 ≤
      (fibreForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m) (hρ₁₂ m) h₂).q u u)
    (hgc₁ : ∀ m u, δ₀ * ‖(cappedForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m) (hr₁ m)
        h₂).ι u‖ ^ 2 ≤
      (cappedForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m) (hr₁ m) h₂).q u u)
    (hgc₀ : ∀ m u, δ₀ * ‖(cappedForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m) (hr₁ m)
        h₂).ι u‖ ^ 2 ≤
      (cappedForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m) (hr₁ m) h₂).q u u)
    (hΓf₁ : ∀ m, ‖(fibreForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m)
        (hρ₁₂ m) h₂).γ‖ ≤ Γ)
    (hΓf₀ : ∀ m, ‖(fibreForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m)
        (hρ₁₂ m) h₂).γ‖ ≤ Γ)
    (hΓc₁ : ∀ m, ‖(cappedForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m) (hr₁ m)
        h₂).γ‖ ≤ Γ)
    (hΓc₀ : ∀ m, ‖(cappedForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m) (hr₁ m)
        h₂).γ‖ ≤ Γ)
    (hPi₁ : ∀ m, hsNorm ((fibreForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m)
        (hρ₁₂ m) h₂).P 1) ≤ Pi₀)
    (hPi₀ : ∀ m, hsNorm ((fibreForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m)
        (hρ₁₂ m) h₂).P 1) ≤ Pi₀)
    (hℓ : ∀ m, 8 ≤ Real.log (r₀ / (‖(τ m).value‖ / r₀)))
    (hT : ∀ m, 4 ≤ capCutLength (Lcap m) r₀)
    (hℓ' : Tendsto (fun m => Real.log (r₀ / (‖(τ m).value‖ / r₀))) atTop atTop)
    (hT' : Tendsto (fun m => capCutLength (Lcap m) r₀) atTop atTop) :
    Tendsto (fun m =>
      flatFibreSpinLogDet B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (matchedCappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap m) -
          matchedCappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap m)))
      atTop (𝓝 0) := by
  set K₀ := uniformK δ₀ 1 Γ with hK₀
  set M₀ := uniformM δ₀ Pi₀ with hM₀
  set D₀ := capRobinConst 1 with hD₀
  have hK : 0 ≤ K₀ := uniformK_nonneg hδ₀
  have hM : 0 ≤ M₀ := uniformM_nonneg δ₀ Pi₀
  have hD : 0 ≤ D₀ := capRobinConst_nonneg 1
  have hπ := Real.pi_pos
  set c := K₀ ^ 2 * M₀ * (64 * π) + K₀ * (16 * π * (320 + 16 * D₀)) with hc
  have hc0 : 0 ≤ c := by positivity
  refine matchedPair_hdd_of_comparison_noCoeff B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁
    B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ τ Lcap
    (ρ₁ := fun m => ‖(τ m).value‖ / r₀) (ρ₂ := fun _ => r₀) hρ₁ hρ₁₂ (fun _ => h₂) hr₁ h₂
    hZ₁ hZ₀ hbase₁ hbase₀ ?_ (fun _ _ => K₀) (fun _ _ => M₀)
    (fun m lam => capPairA (Real.log (r₀ / (‖(τ m).value‖ / r₀))) (capCutLength (Lcap m) r₀) lam)
    (fun m lam => derivDecay (Real.log (r₀ / (‖(τ m).value‖ / r₀))) (capCutLength (Lcap m) r₀)
      D₀ lam)
    (g := fun lam => 4 * c * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) *
      Real.exp (-(2 * Real.sqrt lam)))
    (integrableOn_decayProfile (4 * c) two_pos) ?_ ?_ ?_ ?_
  · -- `hδ`: Dirichlet cancellation with the exterior isometries
    intro m lam hlam T₁ T₀ T₁' T₀'
    obtain ⟨IX₁⟩ := matched_IX B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m) (hρ₁₂ m) h₂
      (Lcap m) (hr₁ m)
    obtain ⟨IX₀⟩ := matched_IX B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m) (hρ₁₂ m) h₂
      (Lcap m) (hr₁ m)
    exact hδ_nsFibres_matched' B₁ (τ m) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁
      (plumbingSpinAnalyticPartition B₁ (τ m) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)
      (spinAnalyticPartition P₁) B₀ (τ m) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀
      (plumbingSpinAnalyticPartition B₀ (τ m) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)
      (spinAnalyticPartition P₀) (hρ₁ m) (hρ₁ m) (hρ₁₂ m) h₂ (Lcap m) (hr₁ m) h₂ (hr₁ m) h₂
      hlam T₁ T₀ T₁' T₀' IX₁ IX₀
  · intro m lam hlam
    exact matched_pairComparison B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m) (hρ₁₂ m)
      h₂ (Lcap m) (hr₁ m) (hN₁ m) hδ₀ (hgf₁ m) (hgc₁ m) (hΓf₁ m) (hΓc₁ m) (hPi₁ m) (hℓ m) (hT m)
      hlam
  · intro m lam hlam
    exact matched_pairComparison B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m) (hρ₁₂ m)
      h₂ (Lcap m) (hr₁ m) (hN₀ m) hδ₀ (hgf₀ m) (hgc₀ m) (hΓf₀ m) (hΓc₀ m) (hPi₀ m) (hℓ m) (hT m)
      hlam
  · -- `hdom`
    refine Eventually.of_forall fun m lam (hlam : 0 < lam) => ?_
    set φ := (1 + Real.sqrt (4 * lam)) * Real.exp (-Real.sqrt (4 * lam)) with hφ
    have hφ0 : 0 ≤ φ := by have := Real.sqrt_nonneg (4 * lam); positivity
    have h1 := comparison_le_of_bounds hK le_rfl hM le_rfl (capPairA_nonneg _ _ _)
      (capPairA_le_profile (lam := lam) (hℓ m) (hT m)) (derivDecay_nonneg _ _ lam hD)
      (derivDecay_le (D := D₀) (lam := lam) (hℓ m) (hT m) hD)
    have h2 := sqrtProfile_le hlam
    have e : 2 * (K₀ ^ 2 * M₀ * (64 * π * φ) + K₀ * (16 * π * (320 + 16 * D₀) * φ)) =
        2 * c * φ := by rw [hc]; ring
    rw [e] at h1
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * c)
    calc 2 * c * φ ≤ 2 * c * (2 * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) *
          Real.exp (-(2 * Real.sqrt lam))) := this
      _ = _ := by ring
  · -- `hlim`
    intro lam _
    have ha := tendsto_capPairA hℓ' hT' lam
    have hb := tendsto_derivDecay hℓ' hT' D₀ lam
    have h := ((ha.const_mul (K₀ ^ 2)).mul_const M₀).add (hb.const_mul K₀)
    simpa using h

end Pair

end ArithCoh.Jorgenson.Gluing.GluingAssembly
