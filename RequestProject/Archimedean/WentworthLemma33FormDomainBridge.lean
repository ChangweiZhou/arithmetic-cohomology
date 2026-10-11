module

public import RequestProject.Archimedean.WentworthFourierGreenGraph
public import RequestProject.Archimedean.WentworthFourierLpBridge
public import RequestProject.Archimedean.WentworthFourierGreenForm

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: weighted form regularity of harmonic graph inputs

Previously the Green form q_N(f)=Σ n f_n² was available only for
explicitly form-summable inputs, while the harmonic graph is defined
from the L² continuation at the inward radius.

For EVERY positive collar time, this module derives that a graph input
belongs to the actual frequency form domain, via

  f = B_t g - K_t Q f,  B_t g ∈ Dom(N^{1/2}),
  K_t Q f = S_t (S_t (Q f)) ∈ Dom(N^{1/2}).

The proof uses genuine scalar Fourier/exponential bounds; no global
unbounded frequency operator is treated as a continuous endomorphism.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourierGreen
open ArithCoh.Archimedean.WentworthHarmonicQ

/-- The natural unbounded frequency form domain is closed under sums,
proved directly by the square inequality, not assumed linear. -/
theorem formDomain_add (f g : H)
    (hf : FormDomain f) (hg : FormDomain g) :
    FormDomain (f + g) := by
  have hmaj :
      Summable (fun n : ℕ => (2 : ℝ) *
        ((n : ℝ) * (f n)^2 + (n : ℝ) * (g n)^2)) :=
    (hf.add hg).mul_left 2
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hmaj
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  change (n : ℝ) * (f n + g n)^2 ≤
    (2 : ℝ) * ((n : ℝ) * (f n)^2 + (n : ℝ) * (g n)^2)
  nlinarith [mul_nonneg hn (sq_nonneg (f n - g n))]

theorem formDomain_neg (f : H) (hf : FormDomain f) :
    FormDomain (-f) := by
  simpa only [FormDomain, lp.coeFn_neg, Pi.neg_apply, neg_sq] using hf

theorem formDomain_sub (f g : H)
    (hf : FormDomain f) (hg : FormDomain g) :
    FormDomain (f - g) := by
  simpa only [sub_eq_add_neg] using
    formDomain_add f (-g) hf (formDomain_neg g hg)

/-- Frequency-times-squared-outward-weight is uniformly bounded
for ANY fixed positive collar. The constant 1/(2t) is explicit. -/
theorem outward_frequency_sq_le (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (n : ℝ) * (outwardWeight t n)^2 ≤ 1 / (2 * t) := by
  have htemp :
      (outwardWeight t n)^2 =
        Real.exp (-2 * (n : ℝ) * t) := by
    unfold outwardWeight
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [htemp]
  have hExp :
      2 * (n : ℝ) * t ≤ Real.exp (2 * (n : ℝ) * t) := by
    have h := Real.add_one_le_exp (2 * (n : ℝ) * t)
    linarith
  have hprod :
      (2 * (n : ℝ) * t) * Real.exp (-2 * (n : ℝ) * t) ≤ 1 := by
    calc
      _ ≤ Real.exp (2 * (n : ℝ) * t) *
          Real.exp (-2 * (n : ℝ) * t) :=
        mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
      _ = 1 := by
        rw [← Real.exp_add]
        convert Real.exp_zero using 1
        congr 1
        ring
  apply (le_div_iff₀ (by positivity : 0 < 2 * t)).2
  nlinarith [hprod]

/-- The total bounded outward multiplier carries all lp² data into
the true unbounded frequency form domain at positive time. -/
theorem outward_formDomain (t : ℝ) (ht : 0 < t) (g : H) :
    FormDomain (outwardHilbert t ht.le g) := by
  have hs : Summable (fun n : ℕ =>
      (1 / (2 * t)) * (g n)^2) :=
    (hilbert_squareSummable g).mul_left _
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  have hh := outward_frequency_sq_le t ht n
  change (n : ℝ) * (outwardWeight t n * g n)^2 ≤
    (1 / (2 * t)) * (g n)^2
  calc
    _ = ((n : ℝ) * (outwardWeight t n)^2) * (g n)^2 := by ring
    _ ≤ (1 / (2 * t)) * (g n)^2 :=
      mul_le_mul_of_nonneg_right hh (sq_nonneg _)

/-- The checked Fourier radial correction K_t has range INSIDE
the unbounded frequency form domain, by its S_t² factorization. -/
theorem harmonicK_formDomain
    (t : ℝ) (ht : 0 ≤ t) (Q : H →L[ℝ] H) (f : H) :
    FormDomain (harmonicK t ht Q f) := by
  change FormDomain (radialDiagonalCLM t ht (Q f))
  rw [← sqrtCLM_comp_self t ht]
  exact sqrtCLM_mem_formDomain t ht (sqrtCLM t ht (Q f))

/-- For any output g, the literal constructed all-time harmonic inverse
has a weighted frequency-form input at positive collar time. -/
theorem green_inverse_formDomain
    (t : ℝ) (ht : 0 < t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) (g : H) :
    FormDomain (greenHarmonicInverse t ht.le Q hGreen g) := by
  let f := greenHarmonicInverse t ht.le Q hGreen g
  have hA : (1 + harmonicK t ht.le Q) f =
      outwardHilbert t ht.le g := by
    exact greenNormalized_inverse_right t ht.le Q hGreen
      (outwardHilbert t ht.le g)
  have hsum : f + harmonicK t ht.le Q f =
      outwardHilbert t ht.le g := by
    simpa only [ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply] using hA
  have hfEq : f = outwardHilbert t ht.le g -
      harmonicK t ht.le Q f :=
    (eq_sub_iff_add_eq).2 hsum
  change FormDomain f
  rw [hfEq]
  exact formDomain_sub _ _
    (outward_formDomain t ht g)
    (harmonicK_formDomain t ht.le Q f)

/-- EVERY actual harmonic graph input (not only finite Fourier data)
belongs to the weighted Green form domain when the collar is positive. -/
theorem harmonic_graph_formDomain
    (t : ℝ) (ht : 0 < t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) (f : H)
    (hf : HarmonicDomain t Q f) : FormDomain f := by
  let g : H :=
    ⟨(fun n : ℕ => harmonicPosition Q f n t),
      (memℓp_two_iff_squareSummable _).2 hf⟩
  have hg : FormDomain (greenHarmonicInverse t ht.le Q hGreen g) :=
    green_inverse_formDomain t ht Q hGreen g
  have heq : greenHarmonicInverse t ht.le Q hGreen g = f :=
    greenHarmonicInverse_position t ht.le Q hGreen f hf
  rw [heq] at hg
  exact hg

end ArithCoh.Archimedean.WentworthLemma33

end
