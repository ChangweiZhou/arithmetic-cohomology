module
public import RequestProject.Jorgenson.Degeneration.SpinRadialLocalizedKernel

/-! # The actual original heat operator localized in the receiving variable -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder ArithCoh.Archimedean

def radialSchurReceivingRestriction (S : L2SchurKernel (volume : Measure ℝ)
    (volume : Measure ℝ)) (D : Set ℝ) (hD : MeasurableSet D) :
    L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) where
  kernel x y := D.indicator (fun z => S.kernel z y) x
  measurable := S.measurable.indicator (hD.preimage measurable_fst)
  rowConstant := S.rowConstant
  columnConstant := S.columnConstant
  rowConstant_nonneg := S.rowConstant_nonneg
  columnConstant_nonneg := S.columnConstant_nonneg
  row_integrable x := by
    by_cases hx : x ∈ D
    · simpa only [indicator_of_mem hx] using S.row_integrable x
    · simp only [indicator_of_notMem hx, norm_zero]
      exact integrable_zero _ _ _
  column_integrable y := by
    simpa only [norm_indicator_eq_indicator_norm] using (S.column_integrable y).indicator hD
  row_bound x := by
    by_cases hx : x ∈ D
    · simpa only [indicator_of_mem hx] using S.row_bound x
    · simpa only [indicator_of_notMem hx, norm_zero, integral_zero] using S.rowConstant_nonneg
  column_bound y := by
    simp only [norm_indicator_eq_indicator_norm]
    rw [integral_indicator hD]
    exact (setIntegral_le_integral (S.column_integrable y)
      (Eventually.of_forall fun x => norm_nonneg (S.kernel x y))).trans (S.column_bound y)

theorem radialSchurReceivingRestriction_ae (S : L2SchurKernel (volume : Measure ℝ)
    (volume : Measure ℝ)) (D : Set ℝ) (hD : MeasurableSet D) (u : RadialL2) :
    ((radialSchurReceivingRestriction S D hD).operator u : ℝ → ℂ) =ᵐ[volume]
      D.indicator (fun x => S.operator u x) := by
  filter_upwards [(radialSchurReceivingRestriction S D hD).coeFn_toL2 u,
    S.coeFn_toL2 u] with x hx hy
  by_cases h : x ∈ D
  · simp only [radialSchurReceivingRestriction, indicator_of_mem h] at hx ⊢
    exact hx.trans hy.symm
  · simpa only [radialSchurReceivingRestriction, indicator_of_notMem h, zero_mul,
      integral_zero] using hx

def spinRadialLocalizedSchur (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    (t : ℝ) (ht : 0 < t) (D : Set ℝ) (hD : MeasurableSet D) :
    L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) :=
  radialSchurReceivingRestriction (spinRadialGlobalHeatSchur ℓ hℓ n t ht) D hD

theorem spinRadialLocalizedSchur_kernel (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (D : Set ℝ) (hD : MeasurableSet D) :
    (spinRadialLocalizedSchur ℓ hℓ n t ht D hD).kernel =
      spinRadialLocalizedKernel ℓ hℓ n t D := by
  funext x y
  simp only [spinRadialLocalizedSchur,radialSchurReceivingRestriction,
    spinRadialLocalizedKernel,spinRadialGlobalKernel,dif_pos ht]

theorem spinRadialLocalizedSchur_original_heat (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (D : Set ℝ) (hD : MeasurableSet D) (u : RadialL2) :
    ((spinRadialLocalizedSchur ℓ hℓ n t ht D hD).operator u : ℝ → ℂ) =ᵐ[volume]
      D.indicator (fun x => radialModeHeat ℓ hℓ n t u x) := by
  simpa only [spinRadialGlobalHeatSchur_operator ℓ hℓ n ht] using
    radialSchurReceivingRestriction_ae (spinRadialGlobalHeatSchur ℓ hℓ n t ht) D hD u

end ArithCoh.Jorgenson.Degeneration.Spin
