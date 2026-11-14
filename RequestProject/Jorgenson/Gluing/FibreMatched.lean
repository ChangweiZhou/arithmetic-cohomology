module

public import RequestProject.Jorgenson.Gluing.FibreMatchedGap
public import RequestProject.Jorgenson.Gluing.FibreMatchedTrace
public import RequestProject.Jorgenson.Gluing.FibreMatchedHS
public import RequestProject.Jorgenson.ForwardJorgensonM0v7

/-!
# The fibre-side residuals at the matched radii: `GateResiduals` from the capped gap

The three fibre-side fields of `MatchedGluingResiduals` are discharged for every cut radius
`0 < r₀ < ⅛` and every `τ_m → 0`:

* `FibreUniformGapMatched` from the capped gap (`fibreUniformGapMatched_of_capped`,
  `FibreMatchedGap`);
* `FibreUniformTraceMatched` unconditionally (`fibreUniformTraceMatched_of_le`, the
  scale-invariant NS trace bound of `FibreMatchedTrace`);
* `FibreUniformOutsideHSMatched` unconditionally (`fibreUniformOutsideHSMatched_of_tendsto`,
  fixed-log-width collars, `FibreMatchedHS`).

So **`matchedGluingResiduals_of_capped`**: `MatchedGluingResiduals` from the single capped residual
`GluingAssembly.CappedUniformGap r₀`; **`gateResiduals_of_capped`**: `GateResiduals S r₀` from
`CappedGapResiduals S r₀` (the capped gap for both bases of every pair), and the variant
`gateResiduals_of_exteriorCapped` from `ExteriorGap.CappedUniformGap`. Finally
**`jorgenson_theorem_3_13_M0v7_capped`**: milestone M0v7 with the gluing residuals replaced by the
capped gap alone.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open Filter Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.FibreMatched

open ArithCoh.Jorgenson.Gluing.GluingAssembly
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v4

section Surface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- **`MatchedGluingResiduals` from the capped gap alone** (`0 < r₀ < ⅛`, `τ_m → 0`). -/
theorem matchedGluingResiduals_of_capped (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ < 1 / 8) (hcap : GluingAssembly.CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ r₀) :
    MatchedGluingResiduals B S hcharts A P e₁ e₂ he₁ he₂ τ r₀ where
  gapF := fibreUniformGapMatched_of_capped B S hcharts A P e₁ e₂ he₁ he₂ τ hτ hr₀
    (by linarith) hcap
  gapC := hcap
  traceF := fibreUniformTraceMatched_of_le B S hcharts A P e₁ e₂ he₁ he₂ τ hr₀ hr₀'.le
  hsF := fibreUniformOutsideHSMatched_of_tendsto B S P e₁ e₂ he₁ he₂ hcharts A τ hτ hr₀ hr₀'

/-- The same from the `ExteriorGap` form of the capped gap. -/
theorem matchedGluingResiduals_of_exteriorCapped (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ < 1 / 8) {δ L₀ : ℝ} (hδ : 0 < δ)
    (hcap : ExteriorGap.CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ (spinAnalyticPartition P)
      δ L₀) :
    MatchedGluingResiduals B S hcharts A P e₁ e₂ he₁ he₂ τ r₀ :=
  matchedGluingResiduals_of_capped B S hcharts A P e₁ e₂ he₁ he₂ τ hτ hr₀ hr₀'
    (cappedGap_assembly_of_exterior B S hcharts A P e₁ e₂ he₁ he₂ hδ hcap r₀)

end Surface

/-! ### The supply -/

/-- **The remaining (capped-side) residual of the matched gate**: the `L`-uniform capped gap at cut
radius `r₀` for both bases of every supplied pair. -/
def CappedGapResiduals (S : SupplyOfPairs) (r₀ : ℝ) : Prop :=
  ∀ n, GluingAssembly.CappedUniformGap (S.geom n).pair.B₁ (S.geom n).pair.S₁
      (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁
      (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ r₀ ∧
    GluingAssembly.CappedUniformGap (S.geom n).pair.B₀ (S.geom n).pair.S₀
      (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀
      (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ r₀

/-- **`GateResiduals S r₀` from the capped gap** (`0 < r₀ < ⅛`). -/
theorem gateResiduals_of_capped (S : SupplyOfPairs) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 8)
    (hcap : CappedGapResiduals S r₀) : GateResiduals S r₀ := fun n =>
  ⟨matchedGluingResiduals_of_capped (S.geom n).pair.B₁ (S.geom n).pair.S₁
      (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁
      (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.τ
      (S.geom n).pair.τ_tendsto hr₀ hr₀' (hcap n).1,
    matchedGluingResiduals_of_capped (S.geom n).pair.B₀ (S.geom n).pair.S₀
      (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀
      (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.τ
      (S.geom n).pair.τ_tendsto hr₀ hr₀' (hcap n).2⟩

/-- **`GateResiduals S r₀` from the `ExteriorGap` form of the capped gap** (one `δ > 0`, `L₀` per
base). -/
theorem gateResiduals_of_exteriorCapped (S : SupplyOfPairs) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ < 1 / 8)
    (hcap : ∀ n,
      (∃ δ L₀ : ℝ, 0 < δ ∧ ExteriorGap.CappedUniformGap (S.geom n).pair.B₁ (S.geom n).pair.S₁
        (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁
        (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁
        (spinAnalyticPartition (S.geom n).pair.Q₁) δ L₀) ∧
      (∃ δ L₀ : ℝ, 0 < δ ∧ ExteriorGap.CappedUniformGap (S.geom n).pair.B₀ (S.geom n).pair.S₀
        (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀
        (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀
        (spinAnalyticPartition (S.geom n).pair.Q₀) δ L₀)) :
    GateResiduals S r₀ :=
  gateResiduals_of_capped S hr₀ hr₀' fun n => by
    obtain ⟨⟨_, _, hδ₁, h₁⟩, ⟨_, _, hδ₀, h₀⟩⟩ := hcap n
    exact ⟨cappedGap_assembly_of_exterior _ _ _ _ _ _ _ _ _ hδ₁ h₁ r₀,
      cappedGap_assembly_of_exterior _ _ _ _ _ _ _ _ _ hδ₀ h₀ r₀⟩

end ArithCoh.Jorgenson.Gluing.FibreMatched

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v7

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3 ArithCoh.Jorgenson.ForwardJorgensonM0v4
open ArithCoh.Jorgenson.Degeneration.TowerFayFinal

/-- **M0v7 with the gluing residuals reduced to the capped gap** (`0 < r₀ < ⅛`). -/
theorem jorgenson_theorem_3_13_M0v7_capped (hD : CitedDeligne)
    (Gs : JoLu.GluingGateScalarMatched towerSupply7)
    (T : CitedThetaEvV3 towerSupply7 towerFay7) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 8)
    (hcap : Gluing.FibreMatched.CappedGapResiduals towerSupply7 r₀)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v7_residuals hD Gs T hr₀ (by linarith)
    (Gluing.FibreMatched.gateResiduals_of_capped towerSupply7 hr₀ hr₀' hcap) X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v7
