module

public import RequestProject.Jorgenson.Gluing.ExteriorTransfer
public import RequestProject.Jorgenson.Gluing.CappedDensitySplit

/-!
# Gluing assembly, part 1: the T6 identity `hX` without density hypotheses

`ext_hX` / `ext_hX_eventually` (`ExteriorTransfer`) take the two capped density statements
`hDa : ModelDense …`, `hDo : OutsideDense …` of the matched capped base with cut radii
`r₁ = ρ₂`, `r₂ = |τ|/ρ₁`. Both are discharged by `matchedCapModelDense` /
`matchedCapOutsideDense` (`CappedDensitySplit`) at exactly these radii
(`k₁ h₂ k₂ (second_radius_lt h₁ h₁₂ h₂)`):

* **`ext_hX_uncond`**: `conjL U (R_cap(μ) − N_cap(μ)) = R_fib(μ) − 2π N_ann(μ)` for all `μ > 0`;
* **`ext_hX_eventually_uncond`**: the same eventually near any `λ > 0`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.ExteriorTransfer

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.GluingAssembly

section Main

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4) (L : ℝ)
  (k₁ : Real.sqrt 2 * capRadius L < ρ₂) (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hX` with no hypotheses**: the T6 identity, for every `μ > 0`. -/
theorem ext_hX_uncond {μ : ℝ} (hμ : 0 < μ) :
    conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
        ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
            (second_radius_lt h₁ h₁₂ h₂) Pc).R μ -
          (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
            (second_radius_lt h₁ h₁₂ h₂) Pc).R μ) =
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ -
        (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) :=
  ext_hX B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂
    (matchedCapModelDense B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc)
    (matchedCapOutsideDense B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc) hμ

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hX` eventually near `λ > 0`, with no hypotheses.** -/
theorem ext_hX_eventually_uncond {l₀ : ℝ} (hl : 0 < l₀) :
    ∀ᶠ μ in 𝓝 l₀,
      conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
          ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
              (second_radius_lt h₁ h₁₂ h₂) Pc).R μ -
            (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
              (second_radius_lt h₁ h₁₂ h₂) Pc).R μ) =
        (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ -
          (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) :=
  ext_hX_eventually B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂
    (matchedCapModelDense B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc)
    (matchedCapOutsideDense B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc) hl

end Main

end ArithCoh.Jorgenson.Gluing.GluingAssembly
