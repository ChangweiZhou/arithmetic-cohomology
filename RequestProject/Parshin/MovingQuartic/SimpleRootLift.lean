import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! An elementary finite Hensel construction for integer polynomials.
The input is one root and a derivative inverse modulo a fixed integer.
All higher roots are constructed, not supplied as hypotheses. -/
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MovingQuartic
open Polynomial

theorem polynomial_congruent (P : Polynomial ℤ) {m a b : ℤ} (hab : m ∣ a-b) :
    m ∣ P.eval a-P.eval b := hab.trans (sub_dvd_eval_sub a b P)

theorem quadratic_taylor_divisibility (P : Polynomial ℤ) (r h : ℤ) :
    h^2 ∣ P.eval (r+h)-P.eval r-h*P.derivative.eval r := by
  have hd : (X : Polynomial ℤ)^2 ∣
      taylor r P-C (P.eval r)-C (P.derivative.eval r)*X := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    interval_cases d <;>
      simp only [coeff_sub, taylor_coeff_zero, taylor_coeff_one,
        coeff_C, coeff_C_mul_X, Nat.reduceEqDiff, if_true, if_false, sub_zero, sub_self]
  obtain ⟨A, hA⟩ := hd
  have he := congrArg (fun f : Polynomial ℤ => f.eval h) hA
  simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow, taylor_eval] at he
  rw [add_comm h r] at he
  exact ⟨A.eval h, by linear_combination he⟩

theorem simple_root_lift (P : Polynomial ℤ) {p : ℤ} {a u r : ℤ}
    (ha : p ∣ u*P.derivative.eval a-1) (hr : p ∣ r-a)
    {n : ℕ} (hn : 1 ≤ n) (hroot : p^n ∣ P.eval r) :
    ∃ s : ℤ, p ∣ s-a ∧ p^(n+1) ∣ P.eval s := by
  have hinv : p ∣ u*P.derivative.eval r-1 := by
    have h := dvd_add ((polynomial_congruent P.derivative hr).mul_left u) ha
    convert h using 1 <;> ring
  obtain ⟨c, hc⟩ := hroot
  obtain ⟨z, hz⟩ := hinv
  let t := -u*c
  let s := r+p^n*t
  refine ⟨s, ?_, ?_⟩
  · have h := dvd_add hr ((dvd_pow_self p (by omega : n ≠ 0)).mul_right t)
    convert h using 1 <;> dsimp [s] <;> ring
  · have hlin : p^(n+1) ∣ P.eval r+p^n*t*P.derivative.eval r := by
      use -c*z
      rw [hc, pow_succ]
      dsimp [t]
      linear_combination -p^n*c*hz
    have htail : p^(n+1) ∣ P.eval s-P.eval r-p^n*t*P.derivative.eval r := by
      apply dvd_trans _ (quadratic_taylor_divisibility P r (p^n*t))
      rw [mul_pow, ← pow_mul]
      exact (pow_dvd_pow p (by omega : n+1 ≤ n*2)).mul_right _
    have h := dvd_add hlin htail
    convert h using 1 <;> ring

theorem simple_roots_all_orders (P : Polynomial ℤ) {p a u : ℤ}
    (hroot : p ∣ P.eval a) (hinv : p ∣ u*P.derivative.eval a-1)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : ℤ, p ∣ r-a ∧ p^n ∣ P.eval r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      exact ⟨a, by simp, by simpa using hroot⟩
    · obtain ⟨r, hr, h⟩ := ih (by omega)
      exact simple_root_lift P hinv hr (by omega) h

end ArithCoh.Parshin.MovingQuartic
