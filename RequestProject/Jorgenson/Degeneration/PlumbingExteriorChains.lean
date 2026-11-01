module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChains
public import RequestProject.Jorgenson.Degeneration.FayExteriorPeriodBounds

/-! # Actual exterior chart chains in the plumbing fibers

The fixed exterior chains lift through the original quotient inclusion, with
joined endpoints preserved as actual surface points. Their periods have uniform
first-order error and converge to the seed periods. A zero whole-chain kernel
period preserves the corresponding seed period exactly.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Differentials Conformal Fay

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X}

/-- Lift the actual fixed exterior arc, preserving every segment and join. -/
def exteriorChartChain (τ : Parameter)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) :
    ChartChain (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) n where
  index k := Sum.inl (C.index k)
  curve := C.curve
  smooth := C.smooth
  mem := C.mem
  join k := congrArg (exteriorInclusion B τ) (C.join k)

@[simp] theorem exteriorChartChain_start (τ : Parameter)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) :
    (exteriorChartChain τ hcharts hfirst hsecond C).start = exteriorInclusion B τ C.start := rfl

@[simp] theorem exteriorChartChain_finish (τ : Parameter)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) :
    (exteriorChartChain τ hcharts hfirst hsecond C).finish = exteriorInclusion B τ C.finish := rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing

namespace ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

theorem exterior_chain_integral (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) :
    (exteriorChartChain τ hcharts hfirst hsecond C).integral
      (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) =
        C.integral (D.exterior τ.value hτ) := rfl

/-- The fixed normalized kernel has zero period on the whole chain;
individual segment periods need not vanish. -/
theorem exterior_chain_normalization (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n)
    (hzero : ∀ j, C.integral (D.kernel j) = 0) :
    (exteriorChartChain τ hcharts hfirst hsecond C).integral
      (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) = C.integral D.seed := by
  rw [exterior_chain_integral]
  unfold exterior sewnExterior exteriorCorrection
  rw [C.integral_add, C.integral_add, C.integral_map, C.integral_map, hzero 0, hzero 1]
  simp

theorem exterior_chain_first_order (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (τ : Parameter) (hτ : ‖τ.value‖ < D.radius)
      (ha : D.columns.admissible τ.value), ‖τ.value‖ ≤ D.radius / 2 →
      ‖(exteriorChartChain τ hcharts hfirst hsecond C).integral
        (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) - C.integral D.seed‖ ≤ N * ‖τ.value‖ := by
  choose c hc hb using (fun k : Fin (n + 1) => D.exterior_period_first_order he₁ he₂ hcharts hfirst
    hsecond (C.index k) (C.curve k) (C.smooth k) (C.mem k))
  refine ⟨∑ k, c k, Finset.sum_nonneg (fun k _ => hc k), ?_⟩
  intro τ hτ ha hsmall
  change ‖(∑ k, period (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha)
      (Sum.inl (C.index k)) (C.curve k)) - (∑ k, period D.seed (C.index k) (C.curve k))‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun k _ => hb k τ hτ ha hsmall)).trans_eq
  exact (Finset.sum_mul _ _ _).symm

theorem exterior_chain_tendsto (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n)
    {α : Type*} {F : Filter α} (τ : α → Parameter)
    (hsmall : ∀ t, ‖(τ t).value‖ < D.radius) (ha : ∀ t, D.columns.admissible (τ t).value)
    (hτ : Tendsto (fun t => (τ t).value) F (𝓝 0)) :
    Tendsto (fun t => (exteriorChartChain (τ t) hcharts hfirst hsecond C).integral
      (D.differential he₁ he₂ hcharts hfirst hsecond (τ t) (hsmall t) (ha t)))
      F (𝓝 (C.integral D.seed)) := by
  change Tendsto (fun t => ∑ k, period
    (D.differential he₁ he₂ hcharts hfirst hsecond (τ t) (hsmall t) (ha t))
    (Sum.inl (C.index k)) (C.curve k)) F (𝓝 (∑ k, period D.seed (C.index k) (C.curve k)))
  exact tendsto_finset_sum _ (fun k _ => D.exterior_period_tendsto he₁ he₂ hcharts hfirst hsecond
    (C.index k) (C.curve k) (C.smooth k) (C.mem k) τ hsmall ha hτ)

end ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData
