module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic

/-! A summable majorant of the actual L1 masses controls the literal series.
The proof is Tonelli's theorem for extended nonnegative norms, followed by
the norm inequality for a convergent series. No integral interchange is
assumed as a premise. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

theorem kernelSeries_integrable_and_mass_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → X → ℂ) {a : ℕ → ℝ}
    (hF_meas : ∀ n, Measurable (F n)) (hF_int : ∀ n, Integrable (F n) μ)
    (ha : Summable a) (hbound : ∀ n, (∫ x, ‖F n x‖ ∂μ) ≤ a n)
    (hpointwise : ∀ x, Summable (fun n => F n x)) :
    Integrable (fun x => ∑' n, F n x) μ ∧
      (∫ x, ‖∑' n, F n x‖ ∂μ) ≤ ∑' n, a n := by
  have ha0 (n : ℕ) : 0 ≤ a n :=
    (integral_nonneg (fun x => norm_nonneg (F n x))).trans (hbound n)
  have hm : Measurable (fun x => ∑' n, F n x) := by
    apply measurable_of_tendsto_metrizable
      (fun n => Finset.measurable_sum (Finset.range n) (fun k _ => hF_meas k))
    exact tendsto_pi_nhds.mpr (fun x => (hpointwise x).hasSum.tendsto_sum_nat)
  have hb : (∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ) ≤ ENNReal.ofReal (∑' n, a n) := by
    calc
      _ ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂μ := lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)
      _ = ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ := lintegral_tsum (fun n => (hF_meas n).enorm.aemeasurable)
      _ = ∑' n, ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) := by
        congr 1
        funext n
        exact (ofReal_integral_norm_eq_lintegral_enorm (hF_int n)).symm
      _ ≤ ∑' n, ENNReal.ofReal (a n) := ENNReal.tsum_le_tsum
        (fun n => ENNReal.ofReal_le_ofReal (hbound n))
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg ha0 ha).symm
  have hi : Integrable (fun x => ∑' n, F n x) μ :=
    ⟨hm.aestronglyMeasurable, hb.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg ha0)).mp
  rw [ofReal_integral_norm_eq_lintegral_enorm hi]
  exact hb

end ArithCoh.Archimedean
