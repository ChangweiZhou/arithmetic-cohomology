module

public import RequestProject.Jorgenson.JoLu.VolSplitFibre

/-!
# C2: the volume residuals R1, R2 discharged

With `fibreVolSplit` (R2, `JoLu/VolSplitFibre`, unconditional) and `capVolSplit_of_tendsto`
(R1, `JoLu/VolSplitCap`, for cap lengths `Lcap → ∞`), the C2 residuals reduce to the
`log det*` double difference alone:

* `scalarLogVolDD_tendsto_of_tendsto`: `scalarLogVolDD p Lcap → 0` whenever `Lcap → ∞`;
* **`c3_of_logDetDD`**: `p.C3` from `scalarLogDetDD p Lcap → 0` and `Lcap → ∞`;
* **`ScalarGateResiduals.ofLogDet`** and **`citedJoLuOnPairs_of_logDet`**: C2 on a supply from
  cap lengths `Lcap n → ∞` and the `log det*` limits only.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.JoLu.VolSplit

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.JoLu

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- **The `log vol` double difference tends to 0** for every cap-length sequence `→ ∞`. -/
theorem scalarLogVolDD_tendsto_of_tendsto {Lcap : ℕ → ℝ} (hL : Tendsto Lcap atTop atTop) :
    Tendsto (scalarLogVolDD p Lcap) atTop (𝓝 0) :=
  scalarLogVolDD_tendsto p Lcap (fibreVolSplit p) (capVolSplit_of_tendsto p hL)

/-- **C3 of a pair from the `log det*` double difference alone** (cap lengths `→ ∞`). -/
theorem c3_of_logDetDD [ConnectedSpace X₁] [ConnectedSpace X₀] {Lcap : ℕ → ℝ}
    (hL : Tendsto Lcap atTop atTop) (hdet : Tendsto (scalarLogDetDD p Lcap) atTop (𝓝 0)) :
    p.C3 :=
  c3_of_logDetDD_volSplit p Lcap hdet (fibreVolSplit p) (capVolSplit_of_tendsto p hL)

end Pair

/-- **The C2 residuals from the `log det*` limits alone** (cap lengths `Lcap n → ∞`). -/
def ScalarGateResiduals.ofLogDet (S : SupplyOfPairs) (Lcap : ℕ → ℕ → ℝ)
    (hL : ∀ n, Tendsto (Lcap n) atTop atTop)
    (hdet : ∀ n, Tendsto (scalarLogDetDD (S.geom n).pair (Lcap n)) atTop (𝓝 0)) :
    ScalarGateResiduals S where
  Lcap := Lcap
  hdet := hdet
  hF n := fibreVolSplit (S.geom n).pair
  hC n := capVolSplit_of_tendsto (S.geom n).pair (hL n)

/-- **C2 from the `log det*` limits alone.** -/
def citedJoLuOnPairs_of_logDet (S : SupplyOfPairs) (Lcap : ℕ → ℕ → ℝ)
    (hL : ∀ n, Tendsto (Lcap n) atTop atTop)
    (hdet : ∀ n, Tendsto (scalarLogDetDD (S.geom n).pair (Lcap n)) atTop (𝓝 0)) :
    CitedJoLuOnPairs S :=
  citedJoLuOnPairs_of_residuals S (ScalarGateResiduals.ofLogDet S Lcap hL hdet)

end ArithCoh.Jorgenson.JoLu.VolSplit
