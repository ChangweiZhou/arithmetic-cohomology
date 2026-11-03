import RequestProject.Parshin.IterationFortyOne.TranscendentalBounds
import RequestProject.Parshin.IterationFortyOne.GammaEndpointScaling
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFortyOne
open MeasureTheory Set

/-- The actual improper Euler tail, rather than a numerical placeholder. -/
def gammaTail (s R : ℝ) : ℝ := ∫ x in Ioi R, Real.exp (-x) * x ^ (s-1)

theorem gamma_tail_bounds {s R : ℝ} (hs : 0<s) (hs1 : s≤1) (hR : 1≤R) :
    0≤gammaTail s R ∧ gammaTail s R≤Real.exp (-R) := by
  have hi : IntegrableOn (fun x : ℝ=>Real.exp (-x)*x^(s-1)) (Ioi R) :=
    (Real.GammaIntegral_convergent hs).mono_set (by intro x hx; change R<x at hx; exact lt_trans (by linarith) hx)
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi (fun x hx=>by
      change R<x at hx
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _))
  · unfold gammaTail
    rw [← integral_exp_neg_Ioi R]
    apply setIntegral_mono_on hi (integrableOn_exp_neg_Ioi R) measurableSet_Ioi
    intro x hx
    change R<x at hx
    have hp : x^(s-1)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq (mul_one _)

theorem gamma_tail_32_bound {s : ℝ} (hs : 0<s) (hs1 : s≤1) :
    gammaTail s 32≤1/(expLower 32 70 : ℝ) := by
  have hpos : (0:ℝ)<(expLower 32 70 : ℝ) := by
    rw [exp_tail_value];norm_num
  have he := expLower_le_exp (x:=32) (by norm_num) 70
  have hb := (gamma_tail_bounds hs hs1 (by norm_num : (1:ℝ)≤32)).2
  rw [Real.exp_neg] at hb
  exact hb.trans (by simpa only [one_div] using inv_anti₀ hpos he)

/-- The signed Taylor polynomial integrated by the endpoint certificate. -/
def signedExpPartial (m : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (m+1), (-1:ℝ)^n*t^n/(Nat.factorial n:ℝ)

lemma neg_exp_taylor {t : ℝ} (ht : 0<t) (m : ℕ) :
    taylorWithinEval (fun x : ℝ=>Real.exp (-x)) m (Icc 0 t) 0 t=
      signedExpPartial m t := by
  rw [taylor_within_apply]
  unfold signedExpPartial
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
    (by fun_prop : ContDiffAt ℝ k (fun x : ℝ=>Real.exp (-x)) 0) (by simp [ht.le])]
  have hd : iteratedDeriv k (fun x : ℝ=>Real.exp (-x)) 0=(-1:ℝ)^k := by
    simpa using congrFun (iteratedDeriv_exp_const_mul k (-1)) 0
  rw [hd]
  simp [smul_eq_mul];ring

/-- Taylor's Lagrange remainder gives both signs without alternating-series
monotonicity assumptions; the terms at t=32 initially increase. -/
lemma signed_exp_at_zero (m : ℕ) : signedExpPartial m 0=1 := by
  unfold signedExpPartial
  rw [Finset.sum_eq_single 0]
  · norm_num
  · intro b hb hb0
    simp [zero_pow hb0]
  · simp

theorem signed_exp_bounds {t : ℝ} (ht : 0≤t) (n : ℕ) :
    signedExpPartial (2*n+1) t≤Real.exp (-t) ∧
      Real.exp (-t)≤signedExpPartial (2*n) t := by
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    simp [signed_exp_at_zero]
  · have hr (m : ℕ) : ∃ u∈Ioo 0 t, Real.exp (-t)-signedExpPartial m t=
        (-1:ℝ)^(m+1)*Real.exp (-u)*t^(m+1)/(Nat.factorial (m+1):ℝ) := by
      obtain ⟨u,hu,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h
        (by fun_prop : ContDiffOn ℝ (m+1) (fun x : ℝ=>Real.exp (-x)) (Icc 0 t))
      refine ⟨u,hu,?_⟩
      rw [neg_exp_taylor h] at he
      have hd := congrFun (iteratedDeriv_exp_const_mul (m+1) (-1)) u
      simp only [neg_one_mul] at hd
      rw [hd,sub_zero] at he
      exact he
    obtain ⟨u,hu,he⟩ := hr (2*n+1)
    obtain ⟨v,hv,hf⟩ := hr (2*n)
    have hp : (-1:ℝ)^(2*n+1+1)=1 := by
      rw [show 2*n+1+1=2*(n+1) by omega,pow_mul];norm_num
    have hn : (-1:ℝ)^(2*n+1)= -1 := by
      rw [pow_add,pow_mul];norm_num
    rw [hp] at he
    rw [hn] at hf
    constructor
    · have : 0≤Real.exp (-t)-signedExpPartial (2*n+1) t := by rw [he];positivity
      linarith
    · have : Real.exp (-t)-signedExpPartial (2*n) t≤0 := by
        rw [hf];apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        exact mul_nonpos_of_nonpos_of_nonneg (by have := Real.exp_pos (-v); nlinarith) (by positivity)
      linarith
/-- A finite sum of integrable monomials, equal to the weighted signed Taylor
polynomial away from the measure-zero endpoint t=0. -/
def gammaWeightedPartial (s : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (m+1), (-1:ℝ)^n/(Nat.factorial n:ℝ)*t^((n:ℝ)+s-1)

lemma weighted_partial_eq {t : ℝ} (ht : 0<t) (s : ℝ) (m : ℕ) :
    gammaWeightedPartial s m t=signedExpPartial m t*t^(s-1) := by
  unfold gammaWeightedPartial signedExpPartial
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [show (n:ℝ)+s-1=(n:ℝ)+(s-1) by ring,Real.rpow_add ht,
    Real.rpow_natCast]
  ring

lemma weighted_partial_integrable {s : ℝ} (hs : 0<s) (m : ℕ) :
    IntervalIntegrable (gammaWeightedPartial s m) volume 0 32 := by
  have hi (n : ℕ) : IntervalIntegrable
      (fun t : ℝ=>(-1:ℝ)^n/(Nat.factorial n:ℝ)*t^((n:ℝ)+s-1)) volume 0 32 :=
    (intervalIntegral.intervalIntegrable_rpow' (by have := Nat.cast_nonneg (α:=ℝ) n;linarith)).const_mul _
  convert IntervalIntegrable.sum (Finset.range (m+1)) (fun n hn=>hi n) using 1
  funext t
  simp [gammaWeightedPartial]

lemma weighted_truncated_bounds {s : ℝ} (hs : 0<s) (n : ℕ) :
    (∫ t in (0:ℝ)..32, gammaWeightedPartial s (2*n+1) t)≤
      (∫ t in (0:ℝ)..32, Real.exp (-t)*t^(s-1)) ∧
    (∫ t in (0:ℝ)..32, Real.exp (-t)*t^(s-1))≤
      (∫ t in (0:ℝ)..32, gammaWeightedPartial s (2*n) t) := by
  have hi : IntegrableOn (fun t : ℝ=>Real.exp (-t)*t^(s-1)) (Ioc 0 32) :=
    (Real.GammaIntegral_convergent hs).mono_set Ioc_subset_Ioi_self
  have hw (m : ℕ) : IntegrableOn (gammaWeightedPartial s m) (Ioc 0 32) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (weighted_partial_integrable hs m)
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤32)]
  constructor
  · apply setIntegral_mono_on (hw _) hi measurableSet_Ioc
    intro t ht
    rw [weighted_partial_eq ht.1]
    exact mul_le_mul_of_nonneg_right (signed_exp_bounds ht.1.le n).1
      (Real.rpow_nonneg ht.1.le _)
  · apply setIntegral_mono_on hi (hw _) measurableSet_Ioc
    intro t ht
    rw [weighted_partial_eq ht.1]
    exact mul_le_mul_of_nonneg_right (signed_exp_bounds ht.1.le n).2
      (Real.rpow_nonneg ht.1.le _)

lemma gamma_truncated_add_tail {s : ℝ} (hs : 0<s) :
    Real.Gamma s=(∫ t in (0:ℝ)..32, Real.exp (-t)*t^(s-1))+gammaTail s 32 := by
  rw [Real.Gamma_eq_integral hs]
  unfold gammaTail
  have h32 : IntegrableOn (fun t : ℝ=>Real.exp (-t)*t^(s-1)) (Ioi 32) :=
    (Real.GammaIntegral_convergent hs).mono_set (by
      intro t ht
      change 32<t at ht
      change 0<t
      linarith)
  exact (intervalIntegral.integral_interval_add_Ioi (Real.GammaIntegral_convergent hs) h32).symm
/-- The exact rational partial sum is the integral of the genuine weighted
Taylor polynomial, with integrability proved term by term. -/
lemma weighted_partial_integral_certificate (a m : ℕ) (ha : 0<a) :
    (∫ t in (0:ℝ)..32, gammaWeightedPartial ((a:ℝ)/5) m t)=(gammaPartial a m:ℝ) := by
  have hs : 0<(a:ℝ)/5 := by
    have hpos : 0<(a:ℝ) := by exact_mod_cast ha
    positivity
  have hi (n : ℕ) : IntervalIntegrable
      (fun t : ℝ=>(-1:ℝ)^n/(Nat.factorial n:ℝ)*t^((n:ℝ)+(a:ℝ)/5-1)) volume 0 32 :=
    (intervalIntegral.intervalIntegrable_rpow' (by have := Nat.cast_nonneg (α:=ℝ) n;linarith)).const_mul _
  unfold gammaWeightedPartial
  rw [intervalIntegral.integral_finset_sum (fun n hn=>hi n)]
  simp only [intervalIntegral.integral_const_mul,cutoff_monomial_integral a _ ha]
  unfold gammaPartial
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The analytic Gamma endpoints, discharged from actual Euler integrals,
Taylor's signed remainder, and an explicit improper-tail bound. -/
theorem gamma_endpoint_bounds : GammaEndpointBounds := by
  intro a ha
  have ha0 : 0<a := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    omega
  have ha5 : a≤5 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    omega
  have hs : 0<(a:ℝ)/5 := by
    have hpos : 0<(a:ℝ) := by exact_mod_cast ha0
    positivity
  have hs1 : (a:ℝ)/5≤1 := by
    have hle : (a:ℝ)≤5 := by exact_mod_cast ha5
    linarith
  have hb := weighted_truncated_bounds hs 60
  norm_num only [Nat.reduceAdd,Nat.reduceMul] at hb
  rw [weighted_partial_integral_certificate a 121 ha0,
    weighted_partial_integral_certificate a 120 ha0] at hb
  have hg := gamma_truncated_add_tail hs
  have ht := gamma_tail_bounds hs hs1 (by norm_num : (1:ℝ)≤32)
  have ht32 := gamma_tail_32_bound hs hs1
  constructor
  · unfold gammaLower
    linarith
  · unfold gammaUpper
    push_cast
    linarith

/-- Removing the analytic endpoint premise from the existing consumer. The
geometric height formula is still an explicit separate obligation. -/
theorem height_bound_from_actual_gamma {h : ℝ}
    (hFormula : h=Real.log (4*Real.pi)-(1/2)*Real.log gammaProduct) :
    h < -2597/1000 := height_bound_from_gamma_endpoints gamma_endpoint_bounds hFormula

end ArithCoh.Parshin.IterationFortyOne
