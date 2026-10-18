import RequestProject.Parshin.FocusedSectionsDenominator.CuspCertificates
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Units
variable {K : Type*} [Field K] [CharZero K]
def cubicDiscriminant (a b c d : K) : K := b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

def plusTailDiscriminant (i : K) : K := -(1680679/93312)*i -(32125393/13436928)
def plusTailA (i : K) : K := 12
def plusTailB (i : K) : K := -(7/4)*i +6
def plusTailC (i : K) : K := (14/9)*i -(527/216)
def plusTailD (i : K) : K := (11753/10368)*i -(143/144)
theorem plus_tail_coefficients (i y : K) : Cusps.plusTail i 0 y = plusTailA i*y^3+plusTailB i*y^2+plusTailC i*y+plusTailD i := by
  unfold Cusps.plusTail plusTailA plusTailB plusTailC plusTailD
  ring
theorem plus_tail_discriminant_formula (i : K) (hi : i^2 = -1) : cubicDiscriminant (plusTailA i) (plusTailB i) (plusTailC i) (plusTailD i) = plusTailDiscriminant i := by
  unfold cubicDiscriminant plusTailA plusTailB plusTailC plusTailD plusTailDiscriminant
  linear_combination ((5260591/165888)*i^2 -(12364121/10368)*i +(1608951113/1492992) : K)*hi
theorem plus_tail_norm (i : K) (hi : i^2 = -1) :
  plusTailDiscriminant i*plusTailDiscriminant (-i) = 59604644775390625/180551034077184 := by
  unfold plusTailDiscriminant
  linear_combination (-(2824681901041/8707129344) : K)*hi
theorem plus_tail_nonsingular_certificate (i : K) (hi : i^2 = -1) : plusTailDiscriminant i ≠ 0 := by
  intro h
  have hn := plus_tail_norm i hi
  rw [h,zero_mul] at hn
  norm_num at hn
theorem plus_tail_norm_unit_17 : Nat.Coprime 59604644775390625 17 ∧ Nat.Coprime 180551034077184 17 := by decide +kernel
theorem plus_tail_norm_unit_90040339 : Nat.Coprime 59604644775390625 90040339 ∧ Nat.Coprime 180551034077184 90040339 := by decide +kernel

def minusTailDiscriminant (i : K) : K := (1680679/100192997081088)*i -(32125393/14427791579676672)
def minusTailA (i : K) : K := -(3/16)
def minusTailB (i : K) : K := (59/512)*i -(3/128)
def minusTailC (i : K) : K := (331/18432)*i +(247/6912)
def minusTailD (i : K) : K := -(8695/3538944)*i +(5785/1327104)
theorem minus_tail_coefficients (i y : K) : Cusps.minusTail i 0 y = minusTailA i*y^3+minusTailB i*y^2+minusTailC i*y+minusTailD i := by
  unfold Cusps.minusTail minusTailA minusTailB minusTailC minusTailD
  ring
theorem minus_tail_discriminant_formula (i : K) (hi : i^2 = -1) : cubicDiscriminant (minusTailA i) (minusTailB i) (minusTailC i) (minusTailD i) = minusTailDiscriminant i := by
  unfold cubicDiscriminant minusTailA minusTailB minusTailC minusTailD minusTailDiscriminant
  linear_combination ((6882838579/356241767399424)*i^2 +(21080213/22265110462464)*i +(47191553321/1603087953297408) : K)*hi
theorem minus_tail_norm (i : K) (hi : i^2 = -1) :
  minusTailDiscriminant i*minusTailDiscriminant (-i) = 59604644775390625/208161169866589078408148060995584 := by
  unfold minusTailDiscriminant
  linear_combination (-(2824681901041/10038636664090908488047263744) : K)*hi
theorem minus_tail_nonsingular_certificate (i : K) (hi : i^2 = -1) : minusTailDiscriminant i ≠ 0 := by
  intro h
  have hn := minus_tail_norm i hi
  rw [h,zero_mul] at hn
  norm_num at hn
theorem minus_tail_norm_unit_17 : Nat.Coprime 59604644775390625 17 ∧ Nat.Coprime 208161169866589078408148060995584 17 := by decide +kernel
theorem minus_tail_norm_unit_90040339 : Nat.Coprime 59604644775390625 90040339 ∧ Nat.Coprime 208161169866589078408148060995584 90040339 := by decide +kernel

end ArithCoh.Parshin.FocusedSectionsDenominator.Units
