module

public import RequestProject.Archimedean.HeatTwoTermZetaFormula

/-! The finite-cutoff Mellin calculation for the actual two-term heat remainder.
Every power of the cutoff is retained. On the original convergence half-plane,
the regularized zeta formula is the Mellin transform of the positive heat
trace divided by Gamma. The positive Dirichlet interchange is a separate step. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {eigenvalue : ι → ℝ}

theorem hasMellin_one_Ioc_cutoff {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    HasMellin ((Ioc 0 a).indicator (fun _ : ℝ => (1 : ℂ))) s ((a : ℂ) ^ s / s) := by
  have aux1 : -1 < (s - 1).re := by
    simpa only [sub_re, one_re, sub_eq_add_neg] using lt_add_of_pos_left (-1 : ℝ) hs
  have aux2 : s ≠ 0 := by
    intro h
    simpa only [h, zero_re, lt_self_iff_false] using hs
  simp_rw [HasMellin, mellin, MellinConvergent, ← indicator_smul, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioc, smul_eq_mul,
    integral_indicator measurableSet_Ioc, mul_one, IntegrableOn,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
  refine ⟨intervalIntegral.intervalIntegrable_cpow' aux1, ?_⟩
  rw [← intervalIntegral.integral_of_le ha.le, integral_cpow (Or.inl aux1),
    sub_add_cancel, ofReal_zero, zero_cpow aux2, sub_zero]

theorem hasMellin_cpow_Ioc_cutoff {a : ℝ} (ha : 0 < a) (b : ℂ) {s : ℂ}
    (hs : 0 < s.re + b.re) :
    HasMellin ((Ioc 0 a).indicator (fun t : ℝ => (t : ℂ) ^ b)) s
      ((a : ℂ) ^ (s + b) / (s + b)) := by
  have h := hasMellin_one_Ioc_cutoff ha (by rwa [add_re] : 0 < (s + b).re)
  simp_rw [HasMellin, ← MellinConvergent.cpow_smul, ← mellin_cpow_smul,
    ← indicator_smul, smul_eq_mul, mul_one] at h
  exact h

theorem hasMellin_twoTermHeatCutoff (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasMellin ((Ioc 0 a).indicator (fun t : ℝ =>
      Complex.ofReal (E.leading / t + E.constantTerm -
        (Nat.card (ZeroIndex eigenvalue) : ℝ)))) s
      ((E.leading : ℂ) * (a : ℂ) ^ (s - 1) / (s - 1) +
        ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ) *
          (a : ℂ) ^ s / s) := by
  let B : ℂ := ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ)
  let f : ℝ → ℂ := (Ioc 0 a).indicator (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ))
  let g : ℝ → ℂ := (Ioc 0 a).indicator (fun _ : ℝ => (1 : ℂ))
  have hf : HasMellin f s ((a : ℂ) ^ (s - 1) / (s - 1)) := by
    simpa only [f, sub_eq_add_neg] using
      hasMellin_cpow_Ioc_cutoff ha (-1) (by simpa only [neg_re, one_re] using
        (show 0 < s.re + -1 by linarith))
  have hg : HasMellin g s ((a : ℂ) ^ s / s) :=
    hasMellin_one_Ioc_cutoff ha (zero_lt_one.trans hs)
  have heq : (Ioc 0 a).indicator (fun t : ℝ =>
      Complex.ofReal (E.leading / t + E.constantTerm -
        (Nat.card (ZeroIndex eigenvalue) : ℝ))) =
      (fun t => (E.leading : ℂ) • f t + B • g t) := by
    funext t
    by_cases ht : t ∈ Ioc 0 a
    · simp only [f, g, indicator_of_mem ht, smul_eq_mul, Complex.cpow_neg_one,
        mul_one, B, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div]
      ring
    · simp only [f, g, indicator_of_notMem ht, smul_zero, add_zero]
  rw [heq]
  have hadd := hasMellin_add (hf.1.const_smul (E.leading : ℂ)) (hg.1.const_smul B)
  refine ⟨hadd.1, ?_⟩
  rw [hadd.2, mellin_const_smul, mellin_const_smul, hf.2, hg.2]
  simp only [smul_eq_mul, B]
  ring

theorem SpectralControl.positiveHeatFunction_hasMellin_regularized
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (positiveHeatFunction eigenvalue) s
      (mellin (twoTermHeatRemainder eigenvalue E a) s +
        ((E.leading : ℂ) * (a : ℂ) ^ (s - 1) / (s - 1) +
          ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ) *
            (a : ℂ) ^ s / s)) := by
  have hR := S.twoTermHeatRemainder_mellinConvergent E ha haE
    (show -E.exponent < s.re by have h := E.exponent_pos; linarith)
  have hC := hasMellin_twoTermHeatCutoff E ha hs
  have hadd := hasMellin_add hR hC.1
  have heq : (fun t => twoTermHeatRemainder eigenvalue E a t +
      (Ioc 0 a).indicator (fun u : ℝ => Complex.ofReal (E.leading / u + E.constantTerm -
        (Nat.card (ZeroIndex eigenvalue) : ℝ))) t) = positiveHeatFunction eigenvalue := by
    funext t
    exact sub_add_cancel _ _
  rw [heq] at hadd
  exact ⟨hadd.1, hadd.2.trans (congrArg (fun z =>
    mellin (twoTermHeatRemainder eigenvalue E a) s + z) hC.2)⟩

theorem SpectralControl.twoTermMellinZeta_eq_positiveHeatMellin
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) {s : ℂ} (hs : 1 < s.re) :
    twoTermMellinZeta eigenvalue E a s =
      mellin (positiveHeatFunction eigenvalue) s * (Complex.Gamma s)⁻¹ := by
  have hs0 : s ≠ 0 := by
    intro h
    have : s.re = 0 := by rw [h, zero_re]
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := sub_eq_zero.mp h
    have : s.re = 1 := by rw [this, one_re]
    linarith
  rw [twoTermMellinZeta, (S.positiveHeatFunction_hasMellin_regularized E ha haE hs).2,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s, ← mul_assoc]
  congr 1
  field_simp [hs0, hs1] <;> ring

end ArithCoh.Archimedean.HeatZetaBridge
