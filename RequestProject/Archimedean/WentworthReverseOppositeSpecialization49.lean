module

public import RequestProject.Archimedean.WentworthReverseLaurentDivision49
public import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false

/-!
# W08 Lemma 4.9, (4.15): opposite-component specialization

At t=0 on the MINUS branch the Fay coordinates obey X=z_- / 2
and Y=-z_- / 2. The differential coefficient is consequently

  W^-_0(z) = -b_0(0)/z
             + sum_{n>=0} (a_n(0)-b_{n+1}(0)) z^n/2^(n+1).

Multiplying by z gives an ordinary formal power series with
constant coefficient -b_0(0) and coefficient of z^(n+1) equal to
(a_n(0)-b_{n+1}(0))/2^(n+1).

Formal vanishing of THIS SPECIFIC series therefore implies exactly
the relations needed for analytic divisibility. This is not an axiom
about each individual coefficient and it is not an assertion that
the actual global differential's vanishing has been formalized.

The outstanding geometric/analytic seam is to identify this formal
series with the Laurent germ of the actual normalized abelian
differential on the minus branch and use its vanishing there.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

/-- The regularized opposite-branch specialization z*W^-_0,
with coefficients extracted literally from Fay's (4.15). -/
def fayOppositeSpecialization (a b : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun
    | 0 => -b 0
    | n + 1 => (a n - b (n + 1)) / (2 : ℂ) ^ (n + 1))

@[simp] theorem fayOppositeSpecialization_coeff_zero
    (a b : ℕ → ℂ) :
    PowerSeries.coeff 0 (fayOppositeSpecialization a b) = -b 0 := by
  simp [fayOppositeSpecialization]

@[simp] theorem fayOppositeSpecialization_coeff_succ
    (a b : ℕ → ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (fayOppositeSpecialization a b) =
      (a n - b (n + 1)) / (2 : ℂ) ^ (n + 1) := by
  simp [fayOppositeSpecialization]

/-- Zero opposite-branch Laurent specialization is equivalent to the
precise order-zero identities used by Wentworth below equation (4.17).
All denominators 2^(n+1) are nonzero in C. -/
theorem fayOppositeSpecialization_eq_zero_iff
    (a b : ℕ → ℂ) :
    fayOppositeSpecialization a b = 0 ↔
      b 0 = 0 ∧ ∀ n, a n = b (n + 1) := by
  constructor
  · intro hz
    have h0 : -b 0 = 0 := by
      simpa using congrArg (PowerSeries.coeff 0) hz
    have hb : b 0 = 0 := by
      simpa using neg_eq_zero.mp h0
    refine ⟨hb, ?_⟩
    intro n
    have hc : (a n - b (n + 1)) / (2 : ℂ) ^ (n + 1) = 0 := by
      simpa using congrArg (PowerSeries.coeff (n + 1)) hz
    have hp : (2 : ℂ) ^ (n + 1) ≠ 0 := by norm_num
    have hd : a n - b (n + 1) = 0 := by
      have hm := congrArg (fun w : ℂ => w * (2 : ℂ) ^ (n + 1)) hc
      simpa [div_eq_mul_inv, hp, mul_assoc] using hm
    exact sub_eq_zero.mp hd
  · rintro ⟨hb, hmatch⟩
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
        simp [hb]
    | succ k =>
        simp [hmatch k]

/-- Thus a SINGLE formal vanishing statement, namely z W^-_0=0
as a formal power series, gives the full family of analytic
quotients in Lemma 4.9. Fay's original analytic coefficient
construction is still an explicit premise. -/
theorem analytic_laurent_quotients_of_opposite_zero
    (a b : ℕ → ℂ → ℂ)
    (ha : ∀ n, AnalyticAt ℂ (a n) 0)
    (hb : ∀ n, AnalyticAt ℂ (b n) 0)
    (hMinusZero : fayOppositeSpecialization
      (fun n => a n 0) (fun n => b n 0) = 0) :
    ∃ (h : ℂ → ℂ) (q : ℕ → ℂ → ℂ),
      AnalyticAt ℂ h 0 ∧
      (∀ n, AnalyticAt ℂ (q n) 0) ∧
      (∀ (t : ℂ), t ≠ 0 → h t = b 0 t / t) ∧
      (∀ (n : ℕ) (t : ℂ), t ≠ 0 →
        q n t = (a n t - b (n + 1) t) / t) := by
  obtain ⟨h0, hMatch⟩ :=
    (fayOppositeSpecialization_eq_zero_iff
      (fun n => a n 0) (fun n => b n 0)).mp hMinusZero
  exact laurent_quotients_regular a b ha hb h0 hMatch

end ArithCoh.Archimedean.WentworthReverse
end
