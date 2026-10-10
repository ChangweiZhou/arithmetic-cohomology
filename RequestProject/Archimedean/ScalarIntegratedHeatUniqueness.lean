module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.
Scalar uniqueness on a closed time interval, first for the differential
equation and then for its literal integral equation. No derivative at the
initial time is required. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Topology

namespace ArithCoh.Archimedean

theorem scalarHeat_unique_of_hasDerivAt {τ : ℝ} (eigenvalue : ℝ) (c : ℝ → ℂ)
    (hc : ContinuousOn c (Icc 0 τ))
    (hd : ∀ r ∈ Ioo 0 τ, HasDerivAt c (-(eigenvalue : ℂ) * c r) r)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    c t = (Real.exp (-t * eigenvalue) : ℂ) * c 0 := by
  let q : ℝ → ℂ := fun r => (Real.exp (eigenvalue * r) : ℂ) * c r
  have hqcont : ContinuousOn q (Icc 0 t) := by
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
    · exact hc.mono (Icc_subset_Icc le_rfl ht.2)
  have hqderiv (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt q 0 r := by
    have he := ((Real.hasDerivAt_exp (eigenvalue * r)).comp r
      ((hasDerivAt_id r).const_mul eigenvalue)).ofReal_comp
    have h := he.mul (hd r ⟨hr.1, hr.2.trans_le ht.2⟩)
    convert h using 1 <;> simp only [Function.comp_apply, mul_one, Complex.ofReal_mul] <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℂ)) ht.1 hqcont hqderiv (intervalIntegrable_const)
  have heq : (Real.exp (eigenvalue * t) : ℂ) * c t = c 0 := by
    have hz : q t - q 0 = 0 := by simpa using hFTC.symm
    simpa only [q, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] using sub_eq_zero.mp hz
  have hexp : (Real.exp (-t * eigenvalue) : ℂ) * (Real.exp (eigenvalue * t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have he : -t * eigenvalue + eigenvalue * t = 0 := by ring
    rw [he, Real.exp_zero, Complex.ofReal_one]
  calc
    c t = (Real.exp (-t * eigenvalue) : ℂ) * ((Real.exp (eigenvalue * t) : ℂ) * c t) := by
      rw [← mul_assoc, hexp, one_mul]
    _ = _ := by rw [heq]

theorem scalarHeat_unique_of_integrated {τ : ℝ} (eigenvalue : ℝ) (c : ℝ → ℂ)
    (hc : ContinuousOn c (Icc 0 τ))
    (heq : ∀ t ∈ Icc 0 τ,
      c t = c 0 - ∫ r in 0..t, (eigenvalue : ℂ) * c r)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    c t = (Real.exp (-t * eigenvalue) : ℂ) * c 0 := by
  apply scalarHeat_unique_of_hasDerivAt eigenvalue c hc ?_ ht
  intro r hr
  have hf : ContinuousOn (fun s => (eigenvalue : ℂ) * c s) (Icc 0 τ) :=
    continuousOn_const.mul hc
  have hi : IntervalIntegrable (fun s => (eigenvalue : ℂ) * c s) volume 0 r :=
    (hf.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le
  have hfc := hf.mono Ioo_subset_Icc_self
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hfc.stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hfc.continuousAt (isOpen_Ioo.mem_nhds hr))
  have hnear : (fun s => c 0 - ∫ u in 0..s, (eigenvalue : ℂ) * c u) =ᶠ[𝓝 r] c := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact (heq s (Ioo_subset_Icc_self hs)).symm
  have hout := ((hasDerivAt_const r (c 0)).sub hd).congr_of_eventuallyEq hnear.symm
  simpa only [zero_sub, neg_mul] using hout

end ArithCoh.Archimedean
