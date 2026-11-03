import RequestProject.Parshin.ArithmeticWeierstrassContact.Polynomial
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.ArithmeticWeierstrassContact
open Polynomial
/-- Explicit order-two local coordinate, centered at y=r. -/
def coordinateJet (r : ℚ) : ℚ[X] :=
  C (r/12)*X+C ((1+50*(r/12)^2)/24)*X^2
/-- The concrete coordinate solves the actual curve equation modulo the
cube of the local parameter. No smoothness/jet identification is assumed. -/
theorem coordinateJet_curve (r : ℚ) :
    X^3 ∣ (branchPolynomial r).comp (coordinateJet r)-(C r+X)^2 := by
  let a : ℚ := r/12
  let b : ℚ := (1+50*a^2)/24
  have ha : (24:ℚ)*a=2*r := by dsimp [a]; ring
  have hb : (24:ℚ)*b-50*a^2=1 := by dsimp [b]; ring
  have hA : (24:ℚ[X])*C a=2*C r := by
    simpa only [map_mul,map_ofNat] using congrArg C ha
  have hB : (24:ℚ[X])*C b-50*(C a)^2=1 := by
    simpa only [map_sub,map_mul,map_pow,map_ofNat,map_one] using congrArg C hb
  refine ⟨-100*C a*C b-50*(C b)^2*X+35*(C a+C b*X)^3-
    10*X*(C a+C b*X)^4+X^2*(C a+C b*X)^5,?_⟩
  rw [branch_expansion]
  simp only [add_comp,sub_comp,mul_comp,pow_comp,X_comp,C_comp,ofNat_comp]
  change ((C a*X+C b*X^2)^5-10*(C a*X+C b*X^2)^4+
    35*(C a*X+C b*X^2)^3-50*(C a*X+C b*X^2)^2+
    24*(C a*X+C b*X^2)+C (r^2))-(C r+X)^2 = _
  rw [map_pow]
  linear_combination X*hA+X^2*hB
end ArithCoh.Parshin.ArithmeticWeierstrassContact
