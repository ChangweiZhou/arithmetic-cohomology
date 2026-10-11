module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness

/-- Integral distance from the two excluded poles removes every real a bound. -/
theorem fixed_size (m n : ℤ) (hn : 0 < n) (hneq : m^2 ≠ 4*n^2) :
    m^2+12*n^2 ≤ 5*n*|m^2-4*n^2| := by
  let M := |m|
  have hM : 0 ≤ M := abs_nonneg m
  have hM2 : M^2 = m^2 := sq_abs m
  have hne : M ≠ 2*n := by intro h; apply hneq; rw [← hM2,h]; ring
  have hgap : M ≤ 2*n-1 ∨ 2*n+1 ≤ M := by omega
  rcases hgap with hlo | hhi
  · have hs : M^2 ≤ (2*n-1)^2 := by nlinarith
    have hB : m^2-4*n^2 ≤ 0 := by nlinarith
    rw [abs_of_nonpos hB]
    have hm := mul_nonneg (show 0 ≤ 5*n+1 by omega) (sub_nonneg.mpr hs)
    have hn1 : 1 ≤ n := by omega
    nlinarith [sq_nonneg (n-1)]
  · have hs : (2*n+1)^2 ≤ M^2 := by nlinarith
    have hB : 0 ≤ m^2-4*n^2 := by nlinarith
    rw [abs_of_nonneg hB]
    have hm := mul_nonneg (show 0 ≤ 5*n-1 by omega) (sub_nonneg.mpr hs)
    have hn1 : 1 ≤ n := by omega
    nlinarith [sq_nonneg (n-1)]

theorem moving_size (P Q : ℤ) (hP : 0 < P) (hQ : 0 < Q) (hQP : Q ≤ 2*P) :
    |4*Q-3*P| ≤ 5*P := by rw [abs_le]; constructor <;> omega
end ArithCoh.Parshin.CianiFullThickness
