import RequestProject.Parshin.IterationTwentyEight.SmoothOctic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyEight
variable {p : ℕ} [Fact p.Prime]

theorem odd_prime_eight_nonzero (hp : p≠2) : (8:ZMod p)≠0 := by
  intro h
  have hd : p∣8 := (ZMod.natCast_eq_zero_iff 8 p).mp h
  have hd2 : p∣2 := (Fact.out : p.Prime).dvd_of_dvd_pow
    (show p∣2^3 by norm_num; exact hd)
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd2)

theorem odd_prime_branch_separable (hp : p≠2) :
    (branchOctic (k:=ZMod p)).Separable :=
  branch_octic_separable (odd_prime_eight_nonzero hp)

theorem odd_prime_octic_chart {y w : ZMod p} (hp : p≠2)
    (h : w^2=y^8+1) : 2*w≠0 ∨ 8*y^7≠0 := by
  have h2 : (2:ZMod p)≠0 := by
    intro hz
    have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
  exact octic_chart_jacobian h2 (odd_prime_eight_nonzero hp) h

end ArithCoh.Parshin.IterationTwentyEight
