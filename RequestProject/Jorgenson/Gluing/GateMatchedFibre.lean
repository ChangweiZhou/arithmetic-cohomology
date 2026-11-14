module

public import RequestProject.Jorgenson.Gluing.GateMatchedBase
public import RequestProject.Jorgenson.Gluing.CollarDtNFlatLink
public import RequestProject.Jorgenson.Degeneration.FibreMarkingAssembly

/-!
# The matched capped base: `X°` is isometric in fibre and base; the fibre-marking gate
(T5 repair, part 3)

* **`X°` agreement (for T5's `Iso`).** On the exterior collar of the cut circle the flat-neck
  fibre metric and the matched capped base metric coincide:
  - first end (neck chart `z` = first marked chart `z`):
    `flatFibreMetric_neck_weight_eq_matchedCappedBaseMetric_first` — on
    `max(4|τ|, √2 δ) ≤ |z| < 1`, `δ = capRadius L`,
    `(flatFibreMetric …).weight (inr ()) z = (matchedCappedBaseMetric … L).weight e₁ z`;
  - second end (neck chart `z = τ/w`, second marked chart `w`):
    `flatFibreMetric_neck_swap_weight_eq_matchedCappedBaseMetric_second` — on
    `max(4|τ|, √2 δ) ≤ |w| < 1`,
    `(flatFibreMetric …).weight (inr ()) (τ/w) · |τ/w²|² = (matchedCappedBaseMetric … L).weight e₂ w`
    (the pull-back of the fibre density by the plumbing map).
  The density forms are `flatNeckDensity_eq_matchedCappedDensity` (first end, in
  `DirichletCancelMetric`) and `flatNeckDensity_swap_mul_eq_matchedCappedDensity` (second end).
* **The C4 gate from the fibre-marking inputs** with the matched cap
  (`theorem312Compact_of_flatMatchedCapDoubleDifference_fibreMarking`, the analogue of
  `FibreMarking.theorem312Compact_of_flatConvexCapDoubleDifference_fibreMarking`).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.DirichletCancel
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.CollarDtN (flatFibreMetric_neck_weight)

/-! ### Density form at the second end -/

/-- **Fibre = matched capped base at the second end (density form).** With `z = τ/w` the neck
coordinate and `w` the second marked coordinate, on `max(4|τ|, √2 δ) ≤ |w|` the pull-back
`flatNeckDensity(τ/w) |τ/w²|²` of the fibre density is the matched capped density of the second
background. -/
theorem flatNeckDensity_swap_mul_eq_matchedCappedDensity (τ : Parameter) (A₁ A₂ : ℂ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hτ : 4 * ‖τ.value‖ ≤ ‖w‖) (hδw : 2 * δ ^ 2 ≤ ‖w‖ ^ 2) :
    flatNeckDensity τ A₁ A₂ (neckSwap τ w) * swapJacobian τ w =
      matchedCappedDensity A₂ δ w := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.2 τ.nonzero
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hs0 : 0 < ‖neckSwap τ w‖ := by
    rw [neckSwap, norm_div]; exact div_pos ht hwn
  have hc0 : endCutoff (Real.log ‖neckSwap τ w‖) = 0 :=
    endCutoff_log_zero hs0 (norm_neckSwap_le hτ)
  have hJ := swapJacobian_inverse τ hw0
  have hJ' : (‖neckSwap τ w‖ ^ 2)⁻¹ * swapJacobian τ w = (‖w‖ ^ 2)⁻¹ := by
    unfold swapJacobian neckSwap
    simp only [norm_div, norm_pow]
    field_simp
  unfold flatNeckDensity
  rw [neckSwap_involutive τ hw0, hc0, matchedCappedDensity, capProfile'_cylinder hδ hδw,
    logCut_eq hw0]
  have : (1 - 0 - endCutoff (Real.log ‖w‖)) * (‖neckSwap τ w‖ ^ 2)⁻¹ +
      0 * A₁ (neckSwap τ w) + endCutoff (Real.log ‖w‖) * A₂ w * swapJacobian τ (neckSwap τ w) =
      (1 - endCutoff (Real.log ‖w‖)) * (‖neckSwap τ w‖ ^ 2)⁻¹ +
        endCutoff (Real.log ‖w‖) * A₂ w * swapJacobian τ (neckSwap τ w) := by ring
  rw [this, add_mul, mul_assoc, hJ', mul_assoc, mul_assoc, hJ]
  ring

/-! ### `X°` agreement on the actual metrics -/

section Iso

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

theorem mem_neck_of_collar {z : ℂ} (hτ : 4 * ‖τ.value‖ ≤ ‖z‖) (hz1 : ‖z‖ < 1) : z ∈ τ.neck := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.2 τ.nonzero
  change ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1
  exact ⟨by linarith, hz1⟩

/-- **`X°` at the first end: fibre metric = matched capped base metric.** On the exterior
collar `max(4|τ|, √2 δ) ≤ |z| < 1` (`δ = capRadius L`), the flat-neck fibre metric in the neck
chart equals the matched capped base metric in the first marked chart (same coordinate `z`). -/
theorem flatFibreMetric_neck_weight_eq_matchedCappedBaseMetric_first (L : ℝ) {z : ℂ}
    (hτ : 4 * ‖τ.value‖ ≤ ‖z‖) (hδz : 2 * capRadius L ^ 2 ≤ ‖z‖ ^ 2) (hz1 : ‖z‖ < 1) :
    (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) z =
      (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z := by
  rw [flatFibreMetric_neck_weight B τ S e₁ e₂ he₁ he₂ hcharts A (mem_neck_of_collar τ hτ hz1),
    matchedCappedBaseMetric_weight_first B S hcharts A e₁ e₂ he₁ he₂ L (by simpa using hz1)]
  refine flatNeckDensity_eq_matchedCappedDensity τ (capRadius_pos L) ?_ hτ hδz
  rw [baseIndex_eq he₁ (hcharts e₁) (he₁ ▸ hcharts e₁)]

/-- **`X°` at the second end: fibre metric = matched capped base metric.** On the exterior
collar `max(4|τ|, √2 δ) ≤ |w| < 1` of the second marked chart, the pull-back of the flat-neck
fibre metric by the plumbing map `w ↦ τ/w` (neck chart) equals the matched capped base metric in
the second marked chart. -/
theorem flatFibreMetric_neck_swap_weight_eq_matchedCappedBaseMetric_second (L : ℝ) {w : ℂ}
    (hτ : 4 * ‖τ.value‖ ≤ ‖w‖) (hδw : 2 * capRadius L ^ 2 ≤ ‖w‖ ^ 2) (hw1 : ‖w‖ < 1) :
    (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) (neckSwap τ w) *
        swapJacobian τ w =
      (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ w := by
  rw [flatFibreMetric_neck_weight B τ S e₁ e₂ he₁ he₂ hcharts A
      (neckSwap_mem τ (mem_neck_of_collar τ hτ hw1)),
    matchedCappedBaseMetric_weight_second B S hcharts A e₁ e₂ he₁ he₂ L (by simpa using hw1),
    flatNeckDensity_swap_mul_eq_matchedCappedDensity τ _ _ (capRadius_pos L) hτ hδw,
    baseIndex_eq he₂ (hcharts e₂) (he₂ ▸ hcharts e₂)]

/-- **`X°` agreement, both ends** (the statement used for the isometries `X°ᵢ ⊂ fibᵢ ≅ X°ᵢ ⊂
capᵢ`): for every point of the exterior collar of either cut circle. -/
theorem flatFibreMetric_eq_matchedCappedBaseMetric_on_exterior (L : ℝ) :
    (∀ z : ℂ, 4 * ‖τ.value‖ ≤ ‖z‖ → 2 * capRadius L ^ 2 ≤ ‖z‖ ^ 2 → ‖z‖ < 1 →
      (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) z =
        (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z) ∧
    (∀ w : ℂ, 4 * ‖τ.value‖ ≤ ‖w‖ → 2 * capRadius L ^ 2 ≤ ‖w‖ ^ 2 → ‖w‖ < 1 →
      (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) (neckSwap τ w) *
          swapJacobian τ w =
        (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ w) :=
  ⟨fun _ h1 h2 h3 =>
      flatFibreMetric_neck_weight_eq_matchedCappedBaseMetric_first B τ S hcharts A e₁ e₂ he₁ he₂
        L h1 h2 h3,
    fun _ h1 h2 h3 =>
      flatFibreMetric_neck_swap_weight_eq_matchedCappedBaseMetric_second B τ S hcharts A e₁ e₂
        he₁ he₂ L h1 h2 h3⟩

end Iso

/-! ### The C4 gate from the fibre-marking inputs, matched cap -/

section Gate

open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.ThetaBridge

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁] [PreconnectedSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀] [PreconnectedSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀))) (τ : ℕ → Parameter)
  (P₁ : SpinAtlas S₁) (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first)
  (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (P₀ : SpinAtlas S₀) (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first)
  (he₂₀ : S₀.chart e₂₀ = B₀.second)
  (N₁ : NormalizedSeedCollection (ι := ι₁) B₁ S₁ e₁₁ e₂₁)
  {r₁ : ℝ} {hr₁ : 1 / 4 < r₁} {hr1₁ : r₁ < 1} (D₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁) (k₁ : ℕ)
  (N₀ : NormalizedSeedCollection (ι := ι₀) B₀ S₀ e₁₀ e₂₀)
  {r₀ : ℝ} {hr₀ : 1 / 4 < r₀} {hr1₀ : r₀ < 1} (D₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀) (k₀ : ℕ)
  (m₁ : ArithCoh.Theta.SymplecticMarking S₁ ι₁) (m₀ : ArithCoh.Theta.SymplecticMarking S₀ ι₀)

/-- **The C4 gate from the fibre-marking inputs, matched cap.** As
`theorem312Compact_of_flatConvexCapDoubleDifference_fibreMarking`, with the matched capped
log-determinants in the double difference. -/
theorem theorem312Compact_of_flatMatchedCapDoubleDifference_fibreMarking
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀)
    (Lcap : ℕ → ℝ)
    (hτ₁ : ∀ n, N₁.parameter (n + k₁) = τ n) (hτ₀ : ∀ n, N₀.parameter (n + k₀) = τ n)
    (hm₁ : ArithCoh.Theta.GenusEqMarkingCard S₁ m₁)
    (hm₀ : ArithCoh.Theta.GenusEqMarkingCard S₀ m₀)
    (hΩ₁ : D₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S₁ m₁)
    (hΩ₀ : D₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S₀ m₀)
    (hV₁ : ArithCoh.Theta.SpinThetaVanishing S₁ m₁ (spinCocycle P₁) (spinData_spinCocycle P₁))
    (hV₀ : ArithCoh.Theta.SpinThetaVanishing S₀ m₀ (spinCocycle P₀) (spinData_spinCocycle P₀))
    (ε₁ : ArithCoh.Theta.HalfChar ι₁) (ε₀ : ArithCoh.Theta.HalfChar ι₀)
    (hε₁ : ArithCoh.Theta.IsSpinCharacteristic S₁ m₁ (spinCocycle P₁) (spinData_spinCocycle P₁)
      ε₁)
    (hε₀ : ArithCoh.Theta.IsSpinCharacteristic S₀ m₀ (spinCocycle P₀) (spinData_spinCocycle P₀)
      ε₀)
    (I₁ : ∀ n, FibreMarkingInput hcharts₁ he₁₁ he₂₁ N₁ D₁ m₁ n)
    (I₀ : ∀ n, FibreMarkingInput hcharts₀ he₁₀ he₂₀ N₀ D₀ m₀ n)
    (hVF₁ : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (I₁ n).marking
      (spinCocycle (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)))
    (hVF₀ : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (I₀ n).marking
      (spinCocycle (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)))
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (hdd : Tendsto (fun n =>
      flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (matchedCappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          matchedCappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) atTop
        (𝓝 0)) :
    CitedInputs.Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ := by
  have f₁ := (tendsto_add_atTop_nat k₁).eventually
    (eventually_fibreSpinNoHarmonic_of_fibreMarking B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ N₁ D₁
      m₁ hm₁ hΩ₁ hV₁ ε₁ hε₁ hbase₁ I₁ hVF₁)
  have f₀ := (tendsto_add_atTop_nat k₀).eventually
    (eventually_fibreSpinNoHarmonic_of_fibreMarking B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ N₀ D₀
      m₀ hm₀ hΩ₀ hV₀ ε₀ hε₀ hbase₀ I₀ hVF₀)
  exact theorem312Compact_of_flatMatchedCapDoubleDifference B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀
    τ P₁ e₁₁ e₂₁ he₁₁ he₂₁ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hm Lcap
    (f₁.mono fun n h => by rw [← hτ₁ n]; exact h)
    (f₀.mono fun n h => by rw [← hτ₀ n]; exact h) hbase₁ hbase₀ hdd

end Gate

end ArithCoh.Jorgenson.Gluing
