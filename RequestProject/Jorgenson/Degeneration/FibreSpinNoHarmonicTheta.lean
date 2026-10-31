module

public import RequestProject.Jorgenson.Gluing.GateCleanupConvexCapGate
public import RequestProject.Jorgenson.ForwardJorgensonThetaBridge
public import RequestProject.Jorgenson.Degeneration.FayActualOneNodePeriods

/-!
# `FibreSpinNoHarmonic` from theta functions (no new analysis)

Route (all on the *actual* plumbing fibres of Codex's Fay construction):

1. **Base.** `BaseSpinNoHarmonic` (h⁰(X, S) = 0) plus the theta package's `SpinThetaVanishing`
   on the base (spin characteristic `0` w.r.t. a marking `m` whose period matrix is Codex's
   `D.oldPeriodMatrix`) gives `θ(0, Ω₀) ≠ 0`.
2. **Degeneration.** `OneNodePeriods.theta_tendsto` (the θ-series step of Theorem 2.4) applied to
   `oneNodePeriods` (the actual cycle-integral period matrices `N.bPeriodMatrix D … n`): with
   `Im Ω₀ > 0` (from `GenusEqMarkingCard` via `riemannBilinear_of_card`),
   `θ(0, Ω_n) → θ(0, Ω₀) ≠ 0`, so eventually `θ(0, Ω_n) ≠ 0`. Codex's theta here is
   `θ[0,0]` (`riemannTheta`, `= (0 : HalfChar).theta · 0`).
3. **Fibre.** `SpinThetaVanishing` on the fibre (characteristic `0` w.r.t. a fibre marking whose
   period matrix is `N.bPeriodMatrix D … n`) gives `h⁰ = 0` for the fibre spin cocycle, which is
   `FibreSpinNoHarmonic` by `ThetaBridge.isEmpty_zeroIndex_iff_h0_eq_zero`.

The fibre characteristic `0` is the base characteristic `0` extended by `0` in the node
direction (the NS twist along the vanishing cycle `A_{g+1}`); this, the marking, and the
identification of the actual period matrix with the marking's `periodMatrix` are hypotheses.

* `eventually_riemannTheta_ne_zero`: step 2 for an arbitrary `OneNodePeriods`.
* `eventually_fibreTheta_ne_zero`: steps 1–2 on the actual fibres.
* `eventually_fibreSpinNoHarmonic`: the full statement, along `N.parameter n`.
* `eventually_fibreSpinNoHarmonic_shift`: along a reindexed `τ n = N.parameter (n + k)`.
* `theorem312Compact_of_flatConvexCapDoubleDifference_theta`: the C4 gate
  `theorem312Compact_of_flatConvexCapDoubleDifference` with `hfib₁, hfib₀` discharged.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.FibreSpinNoHarmonicTheta

open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Gluing

/-! ### Step 2 for an abstract one-node degeneration -/

/-- **θ(0, Ω_t) ≠ 0 eventually**, from `Im Ω₀ > 0` and `θ(0, Ω₀) ≠ 0`
(`OneNodePeriods.theta_tendsto`). -/
theorem eventually_riemannTheta_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Pd : ArithCoh.Jorgenson.Theta.OneNodePeriods ι)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 →
      0 < ArithCoh.Jorgenson.Theta.quad (ArithCoh.Jorgenson.Theta.imMat Pd.Ω0) x)
    (hθ : ArithCoh.Jorgenson.Theta.riemannTheta Pd.Ω0 ≠ 0) :
    ∀ᶠ t in Pd.F, ArithCoh.Jorgenson.Theta.riemannTheta (Pd.Ω t) ≠ 0 := by
  obtain ⟨lam, hlam, hY0⟩ := ArithCoh.Jorgenson.Theta.exists_uniform_of_pos _ hpos
  exact (ArithCoh.Jorgenson.Theta.OneNodePeriods.theta_tendsto (P := Pd) hlam hY0).eventually_ne hθ

/-! ### Steps 1–3 on the actual plumbing fibres -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Q : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
  {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
  (m : ArithCoh.Theta.SymplecticMarking S ι)

/-- **Steps 1–2.** On the actual plumbing fibres, `θ(0, Ω_n) ≠ 0` eventually, where
`Ω_n = N.bPeriodMatrix D … n` is the matrix of actual B-cycle integrals. Inputs: base
h⁰(S) = 0, base `SpinThetaVanishing` with spin characteristic `0` for the marking `m`,
`GenusEqMarkingCard` for `m`, and `D.oldPeriodMatrix = periodMatrix S m`. -/
theorem eventually_fibreTheta_ne_zero
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : D.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) 0)
    (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A Q) :
    ∀ᶠ n in atTop, ArithCoh.Jorgenson.Theta.riemannTheta
      (N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n) ≠ 0 := by
  have h0 : (spinCocycle Q).h0 = 0 := (baseSpinNoHarmonic_iff_h0_eq_zero S hcharts A Q).mp hbase
  have hθ0 : ArithCoh.Jorgenson.Theta.riemannTheta D.oldPeriodMatrix ≠ 0 := by
    have := (hV 0 hε).mp h0
    rw [halfChar_zero_theta_eq_jorgenson, ← hΩ] at this
    exact this
  exact eventually_riemannTheta_ne_zero
    (N.oneNodePeriods D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
    (hpos_of_genusEqMarkingCard S m hm hΩ) hθ0

/-- **`FibreSpinNoHarmonic` eventually, along the Fay parameters `N.parameter n`.**
Fibre inputs (eventually in `n`): a marking `mF n` of the fibre atlas indexed by `ι ⊕ Unit`
whose `periodMatrix` is the actual `N.bPeriodMatrix D … n` (`hΩF`), `SpinThetaVanishing` for the
fibre spin cocycle (`hVF`), and spin characteristic `0` w.r.t. `mF n` (`hεF`). -/
theorem eventually_fibreSpinNoHarmonic
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : D.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) 0)
    (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A Q)
    (mF : ∀ n, ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁)
        (he₂ ▸ hcharts e₂)) (ι ⊕ Unit))
    (hΩF : ∀ᶠ n in atTop, N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n =
      ArithCoh.Theta.periodMatrix _ (mF n))
    (hVF : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (mF n)
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts)))
    (hεF : ∀ᶠ n in atTop, ArithCoh.Theta.IsSpinCharacteristic _ (mF n)
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts)) 0) :
    ∀ᶠ n in atTop, FibreSpinNoHarmonic B (N.parameter n) S hcharts A Q e₁ e₂ he₁ he₂ := by
  filter_upwards [eventually_fibreTheta_ne_zero B S hcharts A Q e₁ e₂ he₁ he₂ N D m hm hΩ hV hε
    hbase, hΩF, hVF, hεF] with n hθ hΩn hVn hεn
  have hθ' : (0 : ArithCoh.Theta.HalfChar (ι ⊕ Unit)).theta
      (ArithCoh.Theta.periodMatrix _ (mF n)) 0 ≠ 0 := by
    rw [halfChar_zero_theta_eq_jorgenson, ← hΩn]
    exact hθ
  have h0 := (hVn 0 hεn).mpr hθ'
  unfold FibreSpinNoHarmonic
  exact (isEmpty_zeroIndex_iff_h0_eq_zero _ _ _ _).mpr h0

/-- **Reindexed form**: along any `τ` with `N.parameter (n + k) = τ n` (the convention of
`GeometricOneNodePair`/`toThetaOneNodePair`). -/
theorem eventually_fibreSpinNoHarmonic_shift (τ : ℕ → Parameter) (k : ℕ)
    (hτ : ∀ n, N.parameter (n + k) = τ n)
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : D.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) 0)
    (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A Q)
    (mF : ∀ n, ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁)
        (he₂ ▸ hcharts e₂)) (ι ⊕ Unit))
    (hΩF : ∀ᶠ n in atTop, N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n =
      ArithCoh.Theta.periodMatrix _ (mF n))
    (hVF : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (mF n)
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts)))
    (hεF : ∀ᶠ n in atTop, ArithCoh.Theta.IsSpinCharacteristic _ (mF n)
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts)) 0) :
    ∀ᶠ n in atTop, FibreSpinNoHarmonic B (τ n) S hcharts A Q e₁ e₂ he₁ he₂ := by
  have h := (tendsto_add_atTop_nat k).eventually
    (eventually_fibreSpinNoHarmonic B S hcharts A Q e₁ e₂ he₁ he₂ N D m hm hΩ hV hε hbase mF
      hΩF hVF hεF)
  filter_upwards [h] with n hn
  rw [← hτ n]
  exact hn

end Fibre

/-! ### The C4 gate with `hfib₁, hfib₀` discharged -/

section Gate

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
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

/-- **The C4 gate with the fibre h⁰ inputs discharged by theta functions.** Compared with
`theorem312Compact_of_flatConvexCapDoubleDifference`, `hfib₁, hfib₀` are replaced by:
the Fay data `N_a, D_a` with `N_a.parameter (n + k_a) = τ n`; base markings `m_a` with
`GenusEqMarkingCard`, `D_a.oldPeriodMatrix = periodMatrix`, `SpinThetaVanishing` and spin
characteristic `0`; and, eventually, fibre markings `mF_a n` with
`N_a.bPeriodMatrix … n = periodMatrix`, `SpinThetaVanishing` and spin characteristic `0`.
`hbase₁, hbase₀` are used both in the gate and for `θ(0, Ω₀) ≠ 0`. -/
theorem theorem312Compact_of_flatConvexCapDoubleDifference_theta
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
    (hε₁ : ArithCoh.Theta.IsSpinCharacteristic S₁ m₁ (spinCocycle P₁) (spinData_spinCocycle P₁) 0)
    (hε₀ : ArithCoh.Theta.IsSpinCharacteristic S₀ m₀ (spinCocycle P₀) (spinData_spinCocycle P₀) 0)
    (mF₁ : ∀ n, ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B₁ (N₁.parameter n) S₁ hcharts₁ (he₁₁ ▸ hcharts₁ e₁₁)
        (he₂₁ ▸ hcharts₁ e₂₁)) (ι₁ ⊕ Unit))
    (mF₀ : ∀ n, ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B₀ (N₀.parameter n) S₀ hcharts₀ (he₁₀ ▸ hcharts₀ e₁₀)
        (he₂₀ ▸ hcharts₀ e₂₀)) (ι₀ ⊕ Unit))
    (hΩF₁ : ∀ᶠ n in atTop,
      N₁.bPeriodMatrix D₁ hcharts₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) n =
        ArithCoh.Theta.periodMatrix _ (mF₁ n))
    (hΩF₀ : ∀ᶠ n in atTop,
      N₀.bPeriodMatrix D₀ hcharts₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) n =
        ArithCoh.Theta.periodMatrix _ (mF₀ n))
    (hVF₁ : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (mF₁ n)
      (spinCocycle (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)))
    (hVF₀ : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (mF₀ n)
      (spinCocycle (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)))
    (hεF₁ : ∀ᶠ n in atTop, ArithCoh.Theta.IsSpinCharacteristic _ (mF₁ n)
      (spinCocycle (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)) 0)
    (hεF₀ : ∀ᶠ n in atTop, ArithCoh.Theta.IsSpinCharacteristic _ (mF₀ n)
      (spinCocycle (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)) 0)
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (hdd : Tendsto (fun n =>
      flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (cappedBaseSpinLogDet' B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          cappedBaseSpinLogDet' B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) atTop (𝓝 0)) :
    CitedInputs.Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ :=
  theorem312Compact_of_flatConvexCapDoubleDifference B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ
    P₁ e₁₁ e₂₁ he₁₁ he₂₁ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hm Lcap
    (eventually_fibreSpinNoHarmonic_shift B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ N₁ D₁ m₁ τ k₁
      hτ₁ hm₁ hΩ₁ hV₁ hε₁ hbase₁ mF₁ hΩF₁ hVF₁ hεF₁)
    (eventually_fibreSpinNoHarmonic_shift B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ N₀ D₀ m₀ τ k₀
      hτ₀ hm₀ hΩ₀ hV₀ hε₀ hbase₀ mF₀ hΩF₀ hVF₀ hεF₀)
    hbase₁ hbase₀ hdd

end Gate

end ArithCoh.Jorgenson.Degeneration.FibreSpinNoHarmonicTheta
