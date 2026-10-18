module

public import RequestProject.Archimedean.WentworthReverseFay49
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness

set_option autoImplicit false

/-!
# Wentworth W08 (4.15)-(4.18): analytic Laurent-germ uniqueness

The preceding reverse producer assumed that the opposite-branch
formal Laurent specialization is literally zero. This file replaces
that assumption with two analytical statements about one actual
function on the limiting opposite component:

  1. Its regularized local Laurent germ has the displayed convergent
     scalar Taylor expansion extracted from the Fay coefficients.
  2. The normalized limiting abelian differential vanishes on a
     neighborhood of that branch's puncture.

The existing Mathlib uniqueness theorem
  HasFPowerSeriesAt.eq_zero_of_eventually
then proves the formal series is zero. Every b0(0)=0 and
a_n(0)=b_(n+1)(0) identity follows by coefficient extraction,
and analytic quotients h and q_n follow from the previously
proved analytic Taylor-division theorem.

This is a real analytic-uniqueness reduction; no coefficientwise
vanishing is assumed. Construction of the genuine normalized
plumbing differential and the original Fay expansion remains the
explicit geometric task.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- Coefficients of the actual z_- times limiting Laurent
specialization, including the exact powers of 2. -/
def fayOppositeTaylorCoeff (a b : ℕ → ℂ) : ℕ → ℂ
  | 0 => -b 0
  | n + 1 => (a n - b (n + 1)) / (2 : ℂ) ^ (n + 1)

/-- The convergent analytic-series representation of the
opposite-component Laurent germ, using Mathlib's 1-variable
formal multilinear series rather than a merely formal ring. -/
def fayOppositeGermSeries (a b : ℕ → ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fayOppositeTaylorCoeff a b)

/-- Locally zero analytic differential coefficient implies that
its EXACT Fay specialization is the zero formal power series.
Neither b0(0)=0 nor the infinitely many coefficient matches
appear as inputs to this theorem. -/
theorem fayOppositeSpecialization_zero_of_analytic_germ
    (a b : ℕ → ℂ) (F : ℂ → ℂ)
    (hF : HasFPowerSeriesAt F (fayOppositeGermSeries a b) 0)
    (hVanish : F =ᶠ[nhds (0 : ℂ)] 0) :
    fayOppositeSpecialization a b = 0 := by
  have hSeries : fayOppositeGermSeries a b = 0 :=
    hF.eq_zero_of_eventually hVanish
  apply PowerSeries.ext
  intro n
  have hCoeff :=
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n)
      hSeries
  have hZero : ∀ m : ℕ,
      FormalMultilinearSeries.coeff (0 : FormalMultilinearSeries ℂ ℂ ℂ) m = 0 :=
    fun _ => rfl
  cases n with
  | zero =>
      simpa [fayOppositeSpecialization, fayOppositeGermSeries,
        fayOppositeTaylorCoeff, hZero] using hCoeff
  | succ n =>
      simpa [fayOppositeSpecialization, fayOppositeGermSeries,
        fayOppositeTaylorCoeff, hZero] using hCoeff

/-- Actual analytic opposite-branch germ representation and its
geometric vanishing produce all the holomorphic divisors needed
by Wentworth Lemma 4.9. There is NO independent assumption
that the formal specialization or any individual coefficient
is zero. -/
theorem analytic_fay_quotients_of_opposite_germ_vanishing
    (a b : ℕ → ℂ → ℂ)
    (ha : ∀ n, AnalyticAt ℂ (a n) 0)
    (hb : ∀ n, AnalyticAt ℂ (b n) 0)
    (F : ℂ → ℂ)
    (hF : HasFPowerSeriesAt F
      (fayOppositeGermSeries
        (fun n => a n 0) (fun n => b n 0)) 0)
    (hVanish : F =ᶠ[nhds (0 : ℂ)] 0) :
    ∃ (h : ℂ → ℂ) (q : ℕ → ℂ → ℂ),
      AnalyticAt ℂ h 0 ∧
      (∀ n, AnalyticAt ℂ (q n) 0) ∧
      (∀ t : ℂ, t ≠ 0 → h t = b 0 t / t) ∧
      (∀ (n : ℕ) (t : ℂ), t ≠ 0 →
        q n t = (a n t - b (n + 1) t) / t) := by
  have hMinus :=
    fayOppositeSpecialization_zero_of_analytic_germ
      (fun n => a n 0) (fun n => b n 0) F hF hVanish
  exact analytic_laurent_quotients_of_opposite_zero
    a b ha hb hMinus

/-- The same genuine zero-germ inputs feed directly into the
finite Fay-to-Wentworth local normal form, not only the
individual analytic quotient functions. -/
theorem fay_finite_normal_of_opposite_germ
    (a b : ℕ → ℂ → ℂ)
    (ha : ∀ n, AnalyticAt ℂ (a n) 0)
    (hb : ∀ n, AnalyticAt ℂ (b n) 0)
    (F : ℂ → ℂ)
    (hF : HasFPowerSeriesAt F
      (fayOppositeGermSeries
        (fun n => a n 0) (fun n => b n 0)) 0)
    (hVanish : F =ᶠ[nhds (0 : ℂ)] 0) :
    ∃ (h : ℂ → ℂ) (q : ℕ → ℂ → ℂ),
      AnalyticAt ℂ h 0 ∧
      (∀ n, AnalyticAt ℂ (q n) 0) ∧
      (∀ (t z : ℂ) (N : ℕ), z ≠ 0 →
        fayFiniteLaurentPlus (fun n => a n t) (fun n => b n t) t z N =
          fayFiniteNormalPlus
            (fun n => a n t) (fun n => b n t)
            (fun n => q n t) (h t) t z N) := by
  have hMinus :=
    fayOppositeSpecialization_zero_of_analytic_germ
      (fun n => a n 0) (fun n => b n 0) F hF hVanish
  exact fay_finite_normal_form_of_opposite_specialization_zero
    a b ha hb hMinus

end ArithCoh.Archimedean.WentworthReverse
end
