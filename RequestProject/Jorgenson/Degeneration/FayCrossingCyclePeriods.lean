module

public import RequestProject.Jorgenson.Degeneration.PlumbingCrossingCycle
public import RequestProject.Jorgenson.Degeneration.FayCrossingAsymptotics

/-! # Complete crossing-cycle period asymptotics

A fixed joined exterior arc closes the actual logarithmic neck path. The
period is the sum of its genuine piecewise smooth exterior and neck integrals.
Combining the derived exterior and neck limits gives the finite constant after
subtracting residue times log τ. A homological symplectic-basis identification
is a separate requirement, not a field of the analytic construction.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

structure CrossingArc (B : BaseCharts X) (S : FiniteHolAtlas X)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) where
  n : ℕ
  chain : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n
  start_eq : chain.start = secondCutPoint B r hr hr1
  finish_eq : chain.finish = firstCutPoint B r hr hr1

def CrossingArc.cyclePath {B : BaseCharts X} {S : FiniteHolAtlas X}
    {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : CrossingArc B S r hr hr1) (τ : Parameter) :
    Path (exteriorInclusion B τ (secondCutPoint B r hr hr1))
      (exteriorInclusion B τ (secondCutPoint B r hr hr1)) :=
  crossingCyclePath B τ S r hr hr1 A.chain A.start_eq A.finish_eq

end ArithCoh.Jorgenson.Degeneration.Plumbing

namespace ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}

def crossingCyclePeriod (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : CrossingArc B S r hr hr1) (τ : Parameter)
    (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value) : ℂ :=
  (exteriorChartChain τ hcharts hfirst hsecond A.chain).integral
    (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) +
  period (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) (Sum.inr ()) (neckCrossing τ r)

theorem crossingCyclePeriod_decompose (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : CrossingArc B S r hr hr1) (τ : Parameter)
    (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value) :
    D.crossingCyclePeriod he₁ he₂ hcharts hfirst hsecond A τ hτ ha =
      (exteriorChartChain τ hcharts hfirst hsecond A.chain).integral
        (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) +
          sewnCrossingPeriod D.columns D.seedCoefficients τ r D.residue := by
  unfold crossingCyclePeriod
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  change deriv (neckCrossing τ r) t *
      sewnDifferential τ D.residue (coefficientFunction (D.columns.solvedCoefficients D.seedCoefficients τ.value) 0)
        (coefficientFunction (D.columns.solvedCoefficients D.seedCoefficients τ.value) 1) (neckCrossing τ r t) = _
  exact mul_comm _ _

/-- The full actual closed crossing cycle has the finite renormalized
period limit, with its fixed exterior arc included. -/
theorem crossingCyclePeriod_log_limit (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : CrossingArc B S r hr hr1)
    {α : Type*} {F : Filter α} (τ : α → Parameter)
    (hsmall : ∀ t, ‖(τ t).value‖ < D.radius) (ha : ∀ t, D.columns.admissible (τ t).value)
    (hτ : Tendsto (fun t => (τ t).value) F (𝓝 0)) :
    Tendsto (fun t => D.crossingCyclePeriod he₁ he₂ hcharts hfirst hsecond A (τ t) (hsmall t) (ha t) -
      D.residue * Complex.log (τ t).value)
      F (𝓝 (A.chain.integral D.seed +
        (-2 * D.residue * (Real.log r : ℂ) + regularCrossingLimit D.seedCoefficients r))) := by
  have hext := D.exterior_chain_tendsto he₁ he₂ hcharts hfirst hsecond A.chain τ hsmall ha hτ
  have hneck := sewnCrossingPeriod_log_limit D.columns D.seedCoefficients
    (by linarith : 0 < r) hr1 D.residue τ hτ
  apply (hext.add hneck).congr
  intro t
  rw [D.crossingCyclePeriod_decompose he₁ he₂ hcharts hfirst hsecond A (τ t) (hsmall t) (ha t)]
  ring

/-- The complete crossing cycle satisfies the first-order remainder
estimate in Fay's corner asymptotic, not merely convergence. -/
theorem crossingCyclePeriod_first_order (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : CrossingArc B S r hr hr1) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (τ : Parameter) (hτ : ‖τ.value‖ < D.radius)
      (ha : D.columns.admissible τ.value), ‖τ.value‖ ≤ D.radius / 2 →
      ‖D.crossingCyclePeriod he₁ he₂ hcharts hfirst hsecond A τ hτ ha -
        D.residue * Complex.log τ.value - (A.chain.integral D.seed +
          (-2 * D.residue * (Real.log r : ℂ) + regularCrossingLimit D.seedCoefficients r))‖ ≤ N * ‖τ.value‖ := by
  obtain ⟨N₀, hN₀, hbound⟩ := D.exterior_chain_first_order he₁ he₂ hcharts hfirst hsecond A.chain
  let N₁ := 4 * ‖D.seedCoefficients‖ / ((1 - r) * r) +
    16 * D.columns.C * ‖D.seedCoefficients‖ * r / (1 - r)
  have hr0 : 0 < r := by linarith
  have hrden : 0 < 1 - r := by linarith
  have hC := D.columns.nonneg_C
  have hN₁ : 0 ≤ N₁ := by dsimp only [N₁]; positivity
  refine ⟨N₀ + N₁, add_nonneg hN₀ hN₁, ?_⟩
  intro τ hτ ha hsmall
  have ht : ‖τ.value‖ < r := by linarith [τ.small]
  have htsq : ‖τ.value‖ ≤ r ^ 2 := by nlinarith [τ.small]
  have hn := regularCrossing_error D.columns D.seedCoefficients τ.value ha hr0 hr1 htsq
  have he := hbound τ hτ ha hsmall
  have hneck : sewnCrossingPeriod D.columns D.seedCoefficients τ r D.residue =
      D.residue * crossingLog τ r +
        regularCrossingCorrection (D.columns.solvedCoefficients D.seedCoefficients τ.value) τ.value r := by
    unfold sewnCrossingPeriod
    rw [sewnDifferential_crossing_period τ r hr0 hr1 ht D.residue _ _
      (coefficientFunction_holomorphic _ 0) (coefficientFunction_holomorphic _ 1)]
    unfold regularCrossingCorrection coefficientPrimitive
    ring
  rw [D.crossingCyclePeriod_decompose he₁ he₂ hcharts hfirst hsecond A τ hτ ha, hneck]
  have hrepr :
      (exteriorChartChain τ hcharts hfirst hsecond A.chain).integral
        (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) +
      (D.residue * crossingLog τ r +
        regularCrossingCorrection (D.columns.solvedCoefficients D.seedCoefficients τ.value) τ.value r) -
      D.residue * Complex.log τ.value - (A.chain.integral D.seed +
        (-2 * D.residue * (Real.log r : ℂ) + regularCrossingLimit D.seedCoefficients r)) =
      ((exteriorChartChain τ hcharts hfirst hsecond A.chain).integral
        (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) - A.chain.integral D.seed) +
      (regularCrossingCorrection (D.columns.solvedCoefficients D.seedCoefficients τ.value) τ.value r -
        regularCrossingLimit D.seedCoefficients r) := by
    unfold crossingLog
    ring
  rw [hrepr]
  apply (norm_add_le _ _).trans
  apply (add_le_add he hn).trans_eq
  dsimp only [N₁]
  ring

end ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData
