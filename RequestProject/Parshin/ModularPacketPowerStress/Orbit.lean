import RequestProject.Parshin.DivisorCuspEscape.FullOrbitCertificates
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Orbit
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
def cubic : Polynomial (ZMod 5) := X^3+X^2+144*X+16
theorem cubic_no_root : ∀ x : ZMod 5, cubic.eval x ≠ 0 := by
  have h : ∀ x : ZMod 5, x^3+x^2+144*x+16 ≠ 0 := by decide +kernel
  simpa [cubic] using h
theorem cubic_irreducible : Irreducible cubic := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : cubic.natDegree=3 := by unfold cubic; compute_degree!
    rw [hd]; decide +kernel
  · exact cubic_no_root
theorem quartic_irreducible :
    Irreducible ArithCoh.Parshin.DivisorCuspEscape.Orbit.quartic19 :=
  ArithCoh.Parshin.DivisorCuspEscape.Orbit.quartic19_irreducible
theorem simple_root :
    (15:ZMod 19)^3+15^2+144*15+16=0 ∧
    3*(15:ZMod 19)^2+2*15+144 ≠ 0 :=
  ArithCoh.Parshin.DivisorCuspEscape.Orbit.cubic19_simple_root
end ArithCoh.Parshin.ModularPacketPowerStress.Orbit
