module

public import RequestProject.Archimedean.ChartL2

/-! # Closed support conditions in the original complex chart L2 space -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

def chartL2Indicator (T : Set ℂ) (hT : MeasurableSet T) (g : ChartL2) : ChartL2 :=
  ((Lp.memLp g).indicator hT).toLp (T.indicator (g : ℂ → ℂ))

theorem coeFn_chartL2Indicator (T : Set ℂ) (hT : MeasurableSet T) (g : ChartL2) :
    (chartL2Indicator T hT g : ℂ → ℂ) =ᵐ[volume] T.indicator g :=
  ((Lp.memLp g).indicator hT).coeFn_toLp

def chartL2IndicatorLinear (T : Set ℂ) (hT : MeasurableSet T) : ChartL2 →ₗ[ℂ] ChartL2 where
  toFun := chartL2Indicator T hT
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coeFn_chartL2Indicator T hT (f + g),
      coeFn_chartL2Indicator T hT f, coeFn_chartL2Indicator T hT g,
      Lp.coeFn_add f g, Lp.coeFn_add (chartL2Indicator T hT f) (chartL2Indicator T hT g)]
      with z h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3]
    by_cases hz : z ∈ T
    · simp only [Set.indicator_of_mem hz, h4, Pi.add_apply]
    · simp only [Set.indicator_of_notMem hz, add_zero]
  map_smul' a f := by
    change chartL2Indicator T hT (a • f) = a • chartL2Indicator T hT f
    apply Lp.ext
    filter_upwards [coeFn_chartL2Indicator T hT (a • f), coeFn_chartL2Indicator T hT f,
      Lp.coeFn_smul a f, Lp.coeFn_smul a (chartL2Indicator T hT f)] with z h1 h2 h3 h4
    rw [h1, h4, Pi.smul_apply, h2]
    by_cases hz : z ∈ T
    · simp only [Set.indicator_of_mem hz, h3, Pi.smul_apply]
    · simp only [Set.indicator_of_notMem hz, smul_zero]

theorem chartL2Indicator_norm_le (T : Set ℂ) (hT : MeasurableSet T) (g : ChartL2) :
    ‖chartL2Indicator T hT g‖ ≤ ‖g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_chartL2Indicator T hT g] with z hz
  rw [hz]
  by_cases ht : z ∈ T
  · simp only [Set.indicator_of_mem ht, le_refl]
  · simp only [Set.indicator_of_notMem ht, norm_zero, norm_nonneg]

def chartL2IndicatorContinuous (T : Set ℂ) (hT : MeasurableSet T) : ChartL2 →L[ℂ] ChartL2 :=
  (chartL2IndicatorLinear T hT).mkContinuous 1 (fun g => by
    simpa only [one_mul] using chartL2Indicator_norm_le T hT g)

theorem chartL2Indicator_eq_zero_iff (T : Set ℂ) (hT : MeasurableSet T) (g : ChartL2) :
    chartL2Indicator T hT g = 0 ↔ ∀ᵐ z ∂volume, z ∈ T → g z = 0 := by
  constructor
  · intro h
    have hz := Lp.eq_zero_iff_ae_eq_zero.mp h
    filter_upwards [hz, coeFn_chartL2Indicator T hT g] with z hzero hcoe ht
    rw [hcoe, Set.indicator_of_mem ht] at hzero
    exact hzero
  · intro h
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [h, coeFn_chartL2Indicator T hT g] with z hz hcoe
    rw [hcoe]
    by_cases ht : z ∈ T
    · rw [Set.indicator_of_mem ht, hz ht]
      rfl
    · exact Set.indicator_of_notMem ht _

theorem isClosed_chartL2_supported (T : Set ℂ) (hT : MeasurableSet T) :
    IsClosed {g : ChartL2 | ∀ᵐ z ∂volume, z ∉ T → g z = 0} := by
  have heq : {g : ChartL2 | ∀ᵐ z ∂volume, z ∉ T → g z = 0} =
      {g : ChartL2 | chartL2IndicatorContinuous Tᶜ hT.compl g = 0} := by
    ext g
    exact (chartL2Indicator_eq_zero_iff Tᶜ hT.compl g).symm
  rw [heq]
  exact isClosed_eq (chartL2IndicatorContinuous Tᶜ hT.compl).continuous continuous_const

end ArithCoh.Archimedean
