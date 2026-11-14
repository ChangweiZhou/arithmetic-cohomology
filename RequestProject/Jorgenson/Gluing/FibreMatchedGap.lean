module

public import RequestProject.Jorgenson.Gluing.ExteriorGapFibre
public import RequestProject.Jorgenson.Gluing.GluingAssemblyResidual

/-!
# The fibre gap at the matched radii from the capped gap (residual `FibreUniformGapMatched`)

The gap `δ ‖ι u‖² ≤ q(u,u)` of an AtlasPort closed form involves only `q` and `ι`, which do not
depend on the trace map, hence not on the cut radii (`atlasClosedForm_gap_indep`). So the uniform
fibre gap of `fibreForm_uniformGap_of_cappedGap` (stated at fixed cut radii `r₀/2 < r₀`) is a gap
of the fibre forms at the matched radii `ρ₁ = |τ_m|/r₀`, `ρ₂ = r₀` as well.

* `cappedGap_assembly_of_exterior`, `cappedGap_exterior_of_assembly`: converters between the two
  formulations of the `L`-uniform capped gap (`ExteriorGap.CappedUniformGap δ L₀` with the
  partition `spinAnalyticPartition P`, and `GluingAssembly.CappedUniformGap r₀`);
* **`fibreUniformGapMatched_of_exterior`**, **`fibreUniformGapMatched_of_capped`**: the residual
  `FibreUniformGapMatched` from either form of the capped gap, for `τ_m → 0`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Manifold ContDiff Topology
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.FibreMatched

open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.UniformGap
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.GluingAssembly
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-! ### Converters between the two capped-gap formulations -/

/-- `ExteriorGap.CappedUniformGap δ L₀` (partition `spinAnalyticPartition P`) gives
`GluingAssembly.CappedUniformGap r₀` for every `r₀`. -/
theorem cappedGap_assembly_of_exterior {δ L₀ : ℝ} (hδ : 0 < δ)
    (hcap : ExteriorGap.CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ (spinAnalyticPartition P)
      δ L₀) (r₀ : ℝ) :
    GluingAssembly.CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ r₀ := by
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL
  intro h₁ h₂ u
  exact hcap L hL r₀ r₀ h₁ h₂ h₁ h₂ u

/-- `GluingAssembly.CappedUniformGap r₀` (`0 < r₀ < ¼`) gives `ExteriorGap.CappedUniformGap δ L₀`
for some `δ > 0`, `L₀` (any partition: the gap involves only `q` and `ι`, which are the same
for every cut). -/
theorem cappedGap_exterior_of_assembly {r₀ : ℝ} (hr₀ : 0 < r₀) (h₂ : r₀ < 1 / 4)
    (hcap : GluingAssembly.CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ r₀) :
    ∃ δ L₀ : ℝ, 0 < δ ∧
      ExteriorGap.CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ (spinAnalyticPartition P)
        δ L₀ := by
  obtain ⟨δ, hδ, H⟩ := hcap
  have hsmall : ∀ᶠ L in atTop, Real.sqrt 2 * capRadius L < r₀ := by
    have h := tendsto_capRadius.const_mul (Real.sqrt 2)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hr₀)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (H.and hsmall)
  refine ⟨δ, L₀, hδ, fun L hL r₁ r₂ k₁ k₁' k₂ k₂' v => ?_⟩
  exact ExteriorGap.atlasClosedForm_gap_indep _ _ _ _ _ _ _
    (fun v => (hL₀ L hL).1 (hL₀ L hL).2 h₂ v) v

/-! ### The fibre gap at the matched radii -/

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`FibreUniformGapMatched` from `ExteriorGap.CappedUniformGap`.** -/
theorem fibreUniformGapMatched_of_exterior (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ < 1 / 4) {δ L₀ : ℝ} (hδ : 0 < δ)
    (hcap : ExteriorGap.CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ (spinAnalyticPartition P)
      δ L₀) :
    FibreUniformGapMatched B S hcharts A P e₁ e₂ he₁ he₂ τ r₀ := by
  obtain ⟨Γ, ρ, hρ, H⟩ := ExteriorGap.fibreForm_uniformGap_of_cappedGap B S hcharts A P e₁ e₂
    he₁ he₂ (spinAnalyticPartition P) (half_pos hr₀) (half_lt_self hr₀) hr₀' hδ hcap
  refine ⟨min (1 / 16) δ / 2, half_pos (lt_min (by norm_num) hδ), ?_⟩
  have hn := hτ.norm
  rw [norm_zero] at hn
  have hc : 0 < min ρ (r₀ / 16) := lt_min hρ (by positivity)
  filter_upwards [hn.eventually (gt_mem_nhds hc)] with m hm
  intro h₁ h₁₂ h₂ u
  have hm1 : ‖(τ m).value‖ < ρ := hm.trans_le (min_le_left _ _)
  have hm2 : ‖(τ m).value‖ < r₀ / 16 := hm.trans_le (min_le_right _ _)
  have h4 : 4 * ‖(τ m).value‖ < r₀ / 2 := by linarith
  have h8 : 8 * ‖(τ m).value‖ ≤ r₀ / 2 := by linarith
  exact ExteriorGap.atlasClosedForm_gap_indep _ _ _ _ _ _ _ (H (τ m) h4 h8 hm1).gap u

/-- **`FibreUniformGapMatched` from `GluingAssembly.CappedUniformGap`** (the `gapC` residual). -/
theorem fibreUniformGapMatched_of_capped (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ < 1 / 4) (hcap : GluingAssembly.CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ r₀) :
    FibreUniformGapMatched B S hcharts A P e₁ e₂ he₁ he₂ τ r₀ := by
  obtain ⟨δ, L₀, hδ, H⟩ := cappedGap_exterior_of_assembly B S hcharts A P e₁ e₂ he₁ he₂ hr₀ hr₀' hcap
  exact fibreUniformGapMatched_of_exterior B S hcharts A P e₁ e₂ he₁ he₂ τ hτ hr₀ hr₀' hδ H

end ArithCoh.Jorgenson.Gluing.FibreMatched
