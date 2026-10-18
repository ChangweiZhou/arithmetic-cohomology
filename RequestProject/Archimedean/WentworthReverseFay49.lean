module

public import RequestProject.Archimedean.WentworthReverseLaurentRegroup49
public import RequestProject.Archimedean.WentworthReverseOppositeSpecialization49

set_option autoImplicit false

/-!
# Wentworth 2008 Lemma 4.9, local reverse assembly

One geometric source-leaf remains for the vanishing-order step:
the normalized family restricted to the negative component must
identify the specialized Laurent series from Fay (4.15) with zero.

From that SINGLE exact specialization, plus Fay's analytic
coefficient functions, this producer now constructs analytic
quotient h(t), q_n(t), and proves all finite W+ normal forms (4.10).

It does NOT claim convergence of the infinite sums f,g, nor that
the original global plumbing differential has been constructed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

/-- The finite-mode W08 (4.10) from zero specialization of
the opposite branch, with no separately assumed b0/t or
(a_n-b_(n+1))/t analytic data. -/
theorem fay_finite_normal_form_of_opposite_specialization_zero
    (a b : ℕ → ℂ → ℂ)
    (ha : ∀ n, AnalyticAt ℂ (a n) 0)
    (hb : ∀ n, AnalyticAt ℂ (b n) 0)
    (hMinus : fayOppositeSpecialization
      (fun n => a n 0) (fun n => b n 0) = 0) :
    ∃ (h : ℂ → ℂ) (q : ℕ → ℂ → ℂ),
      AnalyticAt ℂ h 0 ∧
      (∀ n, AnalyticAt ℂ (q n) 0) ∧
      (∀ (t z : ℂ) (N : ℕ), z ≠ 0 →
        fayFiniteLaurentPlus (fun n => a n t) (fun n => b n t) t z N =
          fayFiniteNormalPlus
            (fun n => a n t) (fun n => b n t)
            (fun n => q n t) (h t) t z N) := by
  obtain ⟨hb0, hmatch⟩ :=
    (fayOppositeSpecialization_eq_zero_iff
      (fun n => a n 0) (fun n => b n 0)).mp hMinus
  exact fay_finite_normal_forms_of_analytic_coefficients
    a b ha hb hb0 hmatch

end ArithCoh.Archimedean.WentworthReverse
end
