module

public import RequestProject.Archimedean.HeatConstructedZetaHolomorphy
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Convex

/-! Independence of the finite cutoff in the actual Mellin continuation.
The explicit pole-removed formula is analytic on a connected half-plane.
The accepted Mellin identity makes two cutoffs agree on Re(s)>1, so the
identity principle gives equality throughout the continuation region and,
in particular, equality of the derivatives at zero. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {eigenvalue : ι → ℝ}

def twoTermMellinZetaPoleRemoved (eigenvalue : ι → ℝ) (E : TwoTermExpansion eigenvalue)
    (a : ℝ) (s : ℂ) : ℂ :=
  ((s - 1) * (s * mellin (twoTermHeatRemainder eigenvalue E a) s +
      (a : ℂ) ^ s * ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ)) +
    (E.leading : ℂ) * s * (a : ℂ) ^ (s - 1)) * (Complex.Gamma (s + 1))⁻¹

theorem twoTermMellinZetaPoleRemoved_eq (E : TwoTermExpansion eigenvalue) (a : ℝ)
    {s : ℂ} (hs : s ≠ 1) :
    twoTermMellinZetaPoleRemoved eigenvalue E a s =
      (s - 1) * twoTermMellinZeta eigenvalue E a s := by
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  dsimp only [twoTermMellinZetaPoleRemoved, twoTermMellinZeta]
  rw [← mul_assoc (s - 1) _ (Complex.Gamma (s + 1))⁻¹]
  congr 1
  field_simp [hne] <;> ring

theorem twoTermMellinZetaPoleRemoved_one (E : TwoTermExpansion eigenvalue) (a : ℝ) :
    twoTermMellinZetaPoleRemoved eigenvalue E a 1 = (E.leading : ℂ) := by
  have hΓ2 : Complex.Gamma ((1 : ℂ) + 1) = 1 := by
    simpa using Complex.Gamma_nat_eq_factorial 1
  simp only [twoTermMellinZetaPoleRemoved, sub_self, zero_mul, zero_add, mul_one,
    Complex.cpow_zero, hΓ2, inv_one]

theorem SpectralControl.twoTermMellinZetaPoleRemoved_differentiableAt
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) {s : ℂ} (hs : -E.exponent < s.re) :
    DifferentiableAt ℂ (twoTermMellinZetaPoleRemoved eigenvalue E a) s := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hR := S.twoTermHeatRemainder_mellin_differentiableAt E ha haE hs
  have hp : DifferentiableAt ℂ (fun w : ℂ => (a : ℂ) ^ w) s :=
    differentiableAt_id.const_cpow (Or.inl ha0)
  have hp' : DifferentiableAt ℂ (fun w : ℂ => (a : ℂ) ^ (w - 1)) s :=
    (differentiableAt_id.sub_const 1).const_cpow (Or.inl ha0)
  have hshift : Differentiable ℂ (fun w : ℂ => w + 1) :=
    differentiable_id.add_const (1 : ℂ)
  have hΓ : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma (w + 1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp hshift) s
  exact ((((differentiableAt_id.sub_const 1).mul
    ((differentiableAt_id.mul hR).add (hp.mul_const _))).add
    ((differentiableAt_id.const_mul (E.leading : ℂ)).mul hp')).mul hΓ)

theorem SpectralControl.twoTermMellinZetaPoleRemoved_analyticOnNhd
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    AnalyticOnNhd ℂ (twoTermMellinZetaPoleRemoved eigenvalue E a)
      {s : ℂ | -E.exponent < s.re} := by
  have hd : DifferentiableOn ℂ (twoTermMellinZetaPoleRemoved eigenvalue E a)
      {s : ℂ | -E.exponent < s.re} := fun s hs =>
    (S.twoTermMellinZetaPoleRemoved_differentiableAt E ha haE hs).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

theorem SpectralControl.twoTermMellinZetaPoleRemoved_cutoff_independent
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a b : ℝ} (ha : 0 < a) (haE : a ≤ E.time) (hb : 0 < b) (hbE : b ≤ E.time) :
    EqOn (twoTermMellinZetaPoleRemoved eigenvalue E a)
      (twoTermMellinZetaPoleRemoved eigenvalue E b) {s : ℂ | -E.exponent < s.re} := by
  have h2 : (2 : ℂ) ∈ {s : ℂ | -E.exponent < s.re} := by
    have he := E.exponent_pos
    change -E.exponent < (2 : ℂ).re
    norm_num
    linarith
  have hevent : twoTermMellinZetaPoleRemoved eigenvalue E a =ᶠ[𝓝 (2 : ℂ)]
      twoTermMellinZetaPoleRemoved eigenvalue E b := by
    have hn : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with s hs
    have hs1 : s ≠ 1 := by
      intro h
      simpa only [h, Complex.one_re, lt_self_iff_false] using hs
    rw [twoTermMellinZetaPoleRemoved_eq E a hs1,
      twoTermMellinZetaPoleRemoved_eq E b hs1,
      S.twoTermMellinZeta_eq_positiveHeatMellin E ha haE hs,
      S.twoTermMellinZeta_eq_positiveHeatMellin E hb hbE hs]
  exact (S.twoTermMellinZetaPoleRemoved_analyticOnNhd E ha haE).eqOn_of_preconnected_of_eventuallyEq
    (S.twoTermMellinZetaPoleRemoved_analyticOnNhd E hb hbE)
    (convex_halfSpace_re_gt (-E.exponent)).isPreconnected h2 hevent

theorem SpectralControl.twoTermMellinZeta_cutoff_independent
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a b : ℝ} (ha : 0 < a) (haE : a ≤ E.time) (hb : 0 < b) (hbE : b ≤ E.time)
    {s : ℂ} (hs : -E.exponent < s.re) (hs1 : s ≠ 1) :
    twoTermMellinZeta eigenvalue E a s = twoTermMellinZeta eigenvalue E b s := by
  have h := S.twoTermMellinZetaPoleRemoved_cutoff_independent E ha haE hb hbE hs
  rw [twoTermMellinZetaPoleRemoved_eq E a hs1,
    twoTermMellinZetaPoleRemoved_eq E b hs1] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) h

theorem SpectralControl.twoTermMellinZeta_cutoff_eventuallyEq_zero
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a b : ℝ} (ha : 0 < a) (haE : a ≤ E.time) (hb : 0 < b) (hbE : b ≤ E.time) :
    twoTermMellinZeta eigenvalue E a =ᶠ[𝓝 (0 : ℂ)] twoTermMellinZeta eigenvalue E b := by
  have h0 : (0 : ℂ) ∈ twoTermZetaHolomorphyRegion E := by
    constructor
    · simpa only [mem_setOf_eq, Complex.zero_re, neg_lt_zero] using E.exponent_pos
    · simp
  filter_upwards [(twoTermZetaHolomorphyRegion_isOpen E).mem_nhds h0] with s hs
  exact S.twoTermMellinZeta_cutoff_independent E ha haE hb hbE hs.1
    (by simpa only [mem_singleton_iff] using hs.2)

theorem SpectralControl.twoTermMellinZeta_cutoff_deriv_zero
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a b : ℝ} (ha : 0 < a) (haE : a ≤ E.time) (hb : 0 < b) (hbE : b ≤ E.time) :
    deriv (twoTermMellinZeta eigenvalue E a) 0 = deriv (twoTermMellinZeta eigenvalue E b) 0 :=
  (S.twoTermMellinZeta_cutoff_eventuallyEq_zero E ha haE hb hbE).deriv_eq

theorem SpectralControl.twoTermMellinZeta_eq_constructed
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) {s : ℂ}
    (hs : -E.exponent < s.re) (hs1 : s ≠ 1) :
    twoTermMellinZeta eigenvalue E a s = (constructedZetaContinuation S E).zeta s :=
  S.twoTermMellinZeta_cutoff_independent E ha haE E.time_pos le_rfl hs hs1

theorem SpectralControl.twoTermMellinZeta_deriv_zero_eq_constructed
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    deriv (twoTermMellinZeta eigenvalue E a) 0 = deriv (constructedZetaContinuation S E).zeta 0 :=
  S.twoTermMellinZeta_cutoff_deriv_zero E ha haE E.time_pos le_rfl

end ArithCoh.Archimedean.HeatZetaBridge
