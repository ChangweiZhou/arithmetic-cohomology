module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
# Wentworth 2008 Lemma 4.9, equations (4.15)-(4.18):
# analytic division by the plumbing parameter

Fay's convergent Laurent expansion (4.15) has coefficient functions
a_n(t), b_n(t) analytic near t=0. Vanishing of the abelian differential
on the opposite component gives
  b_0(0)=0,  a_n(0)=b_{n+1}(0).
Mathlib's ANALYTIC Taylor theorem, NOT a custom analytic-division axiom,
therefore produces analytic functions h and q_n satisfying exactly
  b_0(t)=t*h(t), a_n(t)-b_{n+1}(t)=t*q_n(t).

This discharges the removable-pole/analytic-divisibility step in the
proof of Lemma 4.9. Construction of Fay's coefficients, derivation of
the vanishing relations from the actual plumbing differential, and
normal convergence of the infinite series are separate remaining tasks.

Primary source: W08, page 347 bottom through page 348 top.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- Analytic division by t at the origin: analyticity and f(0)=0
are enough to construct an analytic quotient G, with a GLOBAL
factorization identity. Uses Mathlib's Taylor expansion with
analytic remainder (n=1), rather than assuming a quotient is analytic. -/
theorem analytic_factor_of_zero
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ t : ℂ, f t = t * G t := by
  obtain ⟨G, hG, hTaylor⟩ := hf.exists_eq_sum_add_pow_mul 1
  refine ⟨G, hG, ?_⟩
  intro t
  simpa [hf0] using hTaylor t

/-- The quotient appearing in Wentworth's formula is equal to
the analytic factor at each nonzero plumbing parameter. -/
theorem analytic_factor_eq_div_of_ne_zero
    (f G : ℂ → ℂ) (hfactor : ∀ t, f t = t * G t)
    (t : ℂ) (ht : t ≠ 0) :
    G t = f t / t := by
  rw [hfactor t]
  field_simp [ht]

/-- The actual algebraic source of regularity for b0/t and
(a_n-b_{n+1})/t in Wentworth page 348.
No analytic quotient is passed as a hypothesis.

Analyticity and the zero-order coefficient identities are the
minimal remaining premises from Fay's expansion (4.15). -/
theorem laurent_coefficient_divisibility
    (a b : ℕ → ℂ → ℂ)
    (ha : ∀ n, AnalyticAt ℂ (a n) 0)
    (hb : ∀ n, AnalyticAt ℂ (b n) 0)
    (hb0 : b 0 0 = 0)
    (hmatch : ∀ n, a n 0 = b (n + 1) 0) :
    ∃ (h : ℂ → ℂ) (q : ℕ → ℂ → ℂ),
      AnalyticAt ℂ h 0 ∧
      (∀ t, b 0 t = t * h t) ∧
      (∀ n, AnalyticAt ℂ (q n) 0 ∧
        ∀ t, a n t - b (n + 1) t = t * q n t) := by
  obtain ⟨h, hAnalytic, hFactor⟩ :=
    analytic_factor_of_zero (b 0) (hb 0) hb0
  have hQ (n : ℕ) :
      ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧
        ∀ t, a n t - b (n + 1) t = t * Q t := by
    have hDiff : AnalyticAt ℂ
        (fun t : ℂ => a n t - b (n + 1) t) 0 := by
      simpa only [Pi.sub_apply] using (ha n).sub (hb (n + 1))
    have hZero :
        (fun t : ℂ => a n t - b (n + 1) t) 0 = 0 := by
      simp [hmatch n]
    exact analytic_factor_of_zero
      (fun t : ℂ => a n t - b (n + 1) t) hDiff hZero
  classical
  let q : ℕ → ℂ → ℂ := fun n => Classical.choose (hQ n)
  refine ⟨h, q, hAnalytic, hFactor, ?_⟩
  intro n
  exact Classical.choose_spec (hQ n)

/-- The specific quotients printed on page 348 have analytic
extensions, and coincide with the actual numerical quotients
away from t=0. -/
theorem laurent_quotients_regular
    (a b : ℕ → ℂ → ℂ)
    (ha : ∀ n, AnalyticAt ℂ (a n) 0)
    (hb : ∀ n, AnalyticAt ℂ (b n) 0)
    (hb0 : b 0 0 = 0)
    (hmatch : ∀ n, a n 0 = b (n + 1) 0) :
    ∃ (h : ℂ → ℂ) (q : ℕ → ℂ → ℂ),
      AnalyticAt ℂ h 0 ∧
      (∀ n, AnalyticAt ℂ (q n) 0) ∧
      (∀ t : ℂ, t ≠ 0 → h t = b 0 t / t) ∧
      (∀ (n : ℕ) (t : ℂ), t ≠ 0 →
        q n t = (a n t - b (n + 1) t) / t) := by
  obtain ⟨h, q, hh, hfactor, hq⟩ :=
    laurent_coefficient_divisibility a b ha hb hb0 hmatch
  refine ⟨h, q, hh, (fun n => (hq n).1), ?_, ?_⟩
  · intro t ht
    exact analytic_factor_eq_div_of_ne_zero (b 0) h hfactor t ht
  · intro n t ht
    exact analytic_factor_eq_div_of_ne_zero
      (fun s => a n s - b (n + 1) s) (q n) (hq n).2 t ht

end ArithCoh.Archimedean.WentworthReverse
end
