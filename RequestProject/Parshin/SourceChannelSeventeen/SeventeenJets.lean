import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.SourceChannelSeventeen.Jets
open Polynomial
abbrev R := QuadraticAlgebra (ZMod 289) 3 0
def root : R := ⟨0,1⟩
def T : R[X] := C root
theorem T_square : T^2=3 := by
  unfold T
  rw [← C_pow]
  congr 1
theorem modulus_zero : (289:R[X])=0 := by
  rw [← C_ofNat,← C_0]
  congr 1

def row0A : R[X] := 51*T +30
def row0H2 : R[X] := 187*X^2*T +77*X^2 +187*X*T +153*T +193
def row0H4 : R[X] := 170*X^4*T +30*X^4 +187*X^3*T +136*X^2*T +193*X^2 +221*X*T +119*T +240
def row0Branch : R[X] := 15*X^4*T +X^4 +10*X^2*T +12*X^2 +9*T +4
theorem row0_first_arithmetic_jet : row0H2^2-4*row0A*row0H4=17*row0Branch := by
  unfold row0H2 row0A row0H4 row0Branch
  linear_combination (289*X^4 +31790*X^3 +64447*X^2 +12138*X -867)*T_square+(7*X^4*T +11*X^4 +22*X^3*T +330*X^3 +138*X^2*T +691*X^2 +158*X*T +126*X -15*T +20)*modulus_zero

def row1A : R[X] := 17*T +9
def row1H2 : R[X] := 17*X^2*T +247*X^2 +238*X*T +34*T +211
def row1H4 : R[X] := 68*X^4*T +185*X^4 +119*X^3*T +187*X^2*T +63*X^2 +221*X*T +17*T +203
def row1Branch : R[X] := X^4*T +X^4 +14*X^2*T +14*X^2 +13*T +13
theorem row1_first_arithmetic_jet : row1H2^2-4*row1A*row1H4=17*row1Branch := by
  unfold row1H2 row1A row1H4 row1Branch
  linear_combination (-4335*X^4 +45084*X^2 +1156*X)*T_square+(-23*X^4*T +143*X^4 +392*X^3*T +44*X^2*T +820*X^2 +320*X*T +12*X -T +128)*modulus_zero

def row2A : R[X] := 221*T +259
def row2H2 : R[X] := 17*X^2*T +212*X^2 +187*X*T +119*T +193
def row2H4 : R[X] := 102*X^4*T +259*X^4 +187*X^3*T +102*X^2*T +193*X^2 +68*X*T +51*T +49
def row2Branch : R[X] := X^4*T +X^4 +5*X^2*T +5*X^2 +4*T +4
theorem row2_first_arithmetic_jet : row2H2^2-4*row2A*row2H4=17*row2Branch := by
  unfold row2H2 row2A row2H4 row2Branch
  linear_combination (-89879*X^4 -158950*X^3 -51153*X^2 -15606*X -30923)*T_square+(-1133*X^4*T -1706*X^4 -396*X^3*T -1650*X^3 -759*X^2*T -940*X^2 +6*X*T -162*X -174*T -368)*modulus_zero

def row3A : R[X] := 85*T +9
def row3H2 : R[X] := 221*X^2*T +42*X^2 +51*X*T +136*T +211
def row3H4 : R[X] := 102*X^4*T +185*X^4 +119*X^3*T +102*X^2*T +226*X^2 +68*X*T +187*T +203
def row3Branch : R[X] := 15*X^4*T +X^4 +11*X^2*T +3*X^2 +8*T +13
theorem row3_first_arithmetic_jet : row3H2^2-4*row3A*row3H4=17*row3Branch := by
  unfold row3H2 row3A row3H4 row3Branch
  linear_combination (14161*X^4 -17918*X^3 +28033*X^2 -9248*X -45084)*T_square+(-167*X^4*T +130*X^4 -186*X^3 +83*X^2*T +324*X^2 +66*X*T -96*X -64*T -340)*modulus_zero

end ArithCoh.Parshin.SourceChannelSeventeen.Jets
