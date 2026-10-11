import RequestProject.Archimedean.HeatKernelParametrixProfile
import Mathlib.Tactic

/-!
Faltings 1984: the already constructed TWO-POINT heat parametrix
correction has an integrable t^(-1/2) majorant at each actual pair of
endpoints (in the abstract measured-kernel calculus).

This reuses the real parametrix producer:
`norm_measureHeatParametrixTerm_le`, not the diagonal heat trace.

IMPORTANT: this proves the small-time integrability of individual
correction terms; it does not by itself construct the global scalar
heat kernel, the infinite corrected-kernel difference, or the
continuous regular part. In particular, line-bundle heat kernels
cannot simply be relabeled scalar Arakelov kernels.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean

/-- The actual n-th parametrix correction is time-integrable, with no
trace/diagonal restriction. The bound is furnished by the already
verified two-point correction estimate. -/
theorem heatParametrixTerm_integrable_smallTime
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K E : ℝ → X → X → ℂ} {B C T τ : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (hτ : 0 < τ) (hτT : τ ≤ T)
    (n : ℕ) (x y : X)
    (hmeas : AEStronglyMeasurable
      (fun t => measureHeatParametrixTerm μ K E n t x y)
      (MeasureTheory.volume.restrict (Ioo 0 τ))) :
    IntegrableOn (fun t => measureHeatParametrixTerm μ K E n t x y)
      (Ioo 0 τ) := by
  have hmajor : IntegrableOn
      (fun t : ℝ => (4 * B * C * (2 * Real.pi * C * Real.sqrt τ) ^ n) /
        Real.sqrt t) (Ioo 0 τ) := by
    have h := (integrableOn_chartHeatTime_inv_sqrt hτ).const_mul
      (4 * B * C * (2 * Real.pi * C * Real.sqrt τ) ^ n)
    convert h using 1
    ext t
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  refine hmajor.mono' hmeas ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro t ht
  have hterm := norm_measureHeatParametrixTerm_le μ hB hC hK hE ht.1 (ht.2.le.trans hτT) n x y
  have hnon : 0 ≤ 4 * B * C / Real.sqrt t := by positivity
  have hg : 0 ≤ 2 * Real.pi * C := by positivity
  have hs : Real.sqrt t ≤ Real.sqrt τ :=
    Real.sqrt_le_sqrt ht.2.le
  have hpow : (2 * Real.pi * C * Real.sqrt t) ^ n ≤
      (2 * Real.pi * C * Real.sqrt τ) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hs hg
  calc
    _ ≤ (4 * B * C / Real.sqrt t) *
        (2 * Real.pi * C * Real.sqrt t) ^ n := hterm
    _ ≤ (4 * B * C / Real.sqrt t) *
        (2 * Real.pi * C * Real.sqrt τ) ^ n :=
      mul_le_mul_of_nonneg_left hpow hnon
    _ = _ := by ring

end ArithCoh.Faltings.Calculus
