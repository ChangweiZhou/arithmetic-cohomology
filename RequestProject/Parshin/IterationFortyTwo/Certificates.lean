import RequestProject.Parshin.IterationFortyTwo.LocalAlgebra

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace ArithCoh.Parshin.IterationFortyTwo

def h5 (t : ℤ) : ℤ := 512*t^5-64*t^3+144*t^2-52*t-1
def h8 (t : ℤ) : ℤ := 524288*t^8+32768*t^6+65536*t^5+9216*t^4-
  4608*t^3-1408*t^2-128*t-3

theorem h5_at_thirteen : h5 13 = 3011*63097 := by norm_num [h5]
theorem h8_at_thirteen : h8 13 = 433*988130667533 := by norm_num [h8]
theorem h8_at_seven : h8 7 = 17^2*10475408477 := by norm_num [h8]

theorem fixed_3011 :
    fixed (13:ZMod 3011) 1337 = 0 ∧ fixedD (13:ZMod 3011) 1337 = 0 ∧
    fixedDD (13:ZMod 3011) 1337 = 1003 ∧
    fixedHessian (13:ZMod 3011) 1337 = 1554 := by
  norm_num [fixed, fixedD, fixedDD, fixedHessian] <;> decide

theorem fixed_63097 :
    fixed (13:ZMod 63097) 25510 = 0 ∧ fixedD (13:ZMod 63097) 25510 = 0 ∧
    fixedDD (13:ZMod 63097) 25510 = 36223 ∧
    fixedHessian (13:ZMod 63097) 25510 = 12481 := by
  norm_num [fixed, fixedD, fixedDD, fixedHessian] <;> decide

theorem moving_433 :
    moving (13:ZMod 433) 400 = 0 ∧ movingD (13:ZMod 433) 400 = 0 ∧
    movingDD (13:ZMod 433) 400 = 161 ∧
    (13:ZMod 433)*28=400+1-3*13*400^2 := by
  norm_num [moving, movingD, movingDD] <;> decide

theorem moving_large :
    moving (13:ZMod 988130667533) 921335155446 = 0 ∧
    movingD (13:ZMod 988130667533) 921335155446 = 0 ∧
    movingDD (13:ZMod 988130667533) 921335155446 = 844625878304 ∧
    (13:ZMod 988130667533)*562203068857 =
      921335155446+1-3*13*921335155446^2 := by
  norm_num [moving, movingD, movingDD] <;> decide

theorem cusp_factorization (u : ZMod 17) :
    moving 7 u = -(u-3)*(u+5)^3 := by
  revert u
  decide

theorem cusp_derivatives :
    moving (7:ZMod 17) 12 = 0 ∧ movingD (7:ZMod 17) 12 = 0 ∧
    movingDD (7:ZMod 17) 12 = 0 ∧ movingDDD (7:ZMod 17) 12 ≠ 0 ∧
    (7:ZMod 17)*7=12+1-3*7*12^2 := by
  norm_num [moving, movingD, movingDD, movingDDD] <;> decide

theorem cusp_not_nodal_hessian (v : ZMod 17)
    (hv : (7:ZMod 17)*v^2=12+1-3*7*12^2) :
    movingHessian 7 12 v = 0 := by
  rw [moving_hessian_identity 7 12 v hv]
  have hd : movingDD (7:ZMod 17) 12=0 := cusp_derivatives.2.2.1
  rw [hd, mul_zero]

theorem cusp_squareclass : ¬ ∃ v : ZMod 17, v^2=7 := by decide
theorem twin_squareclass : ¬ ∃ v : ZMod 433, v^2=28 := by decide

/-- Asymmetric t=11: equation, both partials, and the actual tangent determinant. -/
theorem asymmetric_seven_certificate :
    ((6:ZMod 7)*2*(6+2+1)+11*(6^4+2*2^4+3)=0) ∧
    (2*(6:ZMod 7)*2+2^2+2+44*6^3=0) ∧
    ((6:ZMod 7)^2+2*6*2+6+88*2^3=0) ∧
    ((2*2+132*(6:ZMod 7)^2)*(2*6+264*2^2)-(2*6+2*2+1)^2=3) := by
  norm_num <;> decide

theorem prime_small_factors : Nat.Prime 13 ∧ Nat.Prime 433 ∧
    Nat.Prime 3011 ∧ Nat.Prime 63097 := by norm_num

/-- Exact divisibility orders of the displayed factor values, without resultant identification. -/
theorem simple_factor_orders :
    h5 13 % 3011 = 0 ∧ h5 13 % (3011^2) ≠ 0 ∧
    h5 13 % 63097 = 0 ∧ h5 13 % (63097^2) ≠ 0 ∧
    h8 13 % 433 = 0 ∧ h8 13 % (433^2) ≠ 0 ∧
    h8 13 % 988130667533 = 0 ∧ h8 13 % (988130667533^2) ≠ 0 := by
  norm_num [h5, h8]

def h21 (t : ℤ) : ℤ := 461689330549653504*t^21 + 81757485618167808*t^18 - 8816983743135744*t^17 + 3343941277581312*t^15 - 436257008123904*t^14 - 221194305404928*t^13 + 38681280774144*t^12 - 3393309376512*t^11 - 6722974384128*t^10 - 314914111488*t^9 + 341090500608*t^8 + 60618571776*t^7 - 388104192*t^6 - 1144192256*t^5 - 141769728*t^4 - 8045632*t^3 - 228984*t^2 - 3058*t - 15

theorem asymmetric_factor_order :
    h21 11 % 49 = 0 ∧ h21 11 % 343 ≠ 0 := by norm_num [h21]

theorem cusp_factor_order : h8 7 % (17^2) = 0 ∧ h8 7 % (17^3) ≠ 0 := by
  norm_num [h8]

end ArithCoh.Parshin.IterationFortyTwo
