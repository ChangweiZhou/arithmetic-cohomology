import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.SourceChannelSeventeen.Residue
open Polynomial
instance prime17 : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
theorem three_nonsquare : ∀ r : ZMod 17, r^2 ≠ 3 := by decide +kernel
instance nonsplit : Fact (∀ r : ZMod 17, r^2 ≠ 3+0*r) := ⟨by simpa using three_nonsquare⟩
abbrev F := QuadraticAlgebra (ZMod 17) 3 0
def root : F := ⟨0,1⟩
def T : F[X] := C root
theorem root_square : root^2=3 := by
  ext <;> norm_num [root,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
theorem T_square : T^2=3 := by
  unfold T
  rw [← C_pow,root_square,C_ofNat]
theorem seventeen_zero : (17 : F[X])=0 := by
  rw [← C_ofNat,← C_0]
  congr 1

def row0Branch : F[X] := 15*X^4*T +X^4 +10*X^2*T +12*X^2 +9*T +4
def row0Projection : F[X] := 9*X^2 +6
theorem row0_degree : row0Branch.natDegree=4 := by
  unfold row0Branch T
  compute_degree!
def row0Derivative : F[X] := 9*X^3*T +4*X^3 +3*X*T +7*X
theorem row0_derivative : row0Branch.derivative = 60*X^3*T +4*X^3 +20*X*T +24*X := by
  simp [row0Branch,T,derivative_mul,derivative_add,derivative_pow,derivative_X,C_ofNat]
  ring
def row0derivativeA : F[X] := 4*X^2*T +2*X^2 +10*T +5
def row0derivativeB : F[X] := 16*X^3*T +8*X^3
theorem row0_derivative_bezout : row0derivativeA*row0Branch+row0derivativeB*row0Branch.derivative=1 := by
  rw [row0_derivative]
  unfold row0derivativeA row0derivativeB row0Branch
  linear_combination (1020*X^6 +510*X^4 +136*X^2 +90)*T_square+(34*X^6*T +182*X^6 +41*X^4*T +103*X^4 +12*X^2*T +28*X^2 +5*T +17)*seventeen_zero
theorem row0_separable : row0Branch.Separable := by
  rw [separable_def]
  exact ⟨row0derivativeA,row0derivativeB,row0_derivative_bezout⟩
def row0projectionA : F[X] := 10*T +5
def row0projectionB : F[X] := 8*X^2
theorem row0_projection_bezout : row0projectionA*row0Branch+row0projectionB*row0Projection=1 := by
  unfold row0projectionA row0projectionB row0Branch row0Projection
  linear_combination (150*X^4 +100*X^2 +90)*T_square+(5*X^4*T +31*X^4 +10*X^2*T +24*X^2 +5*T +17)*seventeen_zero
theorem row0_projection_disjoint : IsCoprime row0Branch row0Projection := by
  exact ⟨row0projectionA,row0projectionB,row0_projection_bezout⟩
theorem row0_conic_nonsingular_coefficients : (9:ZMod 17)≠0 ∧ (9:ZMod 17)≠0 ∧ (6:ZMod 17)≠0 := by decide +kernel
theorem row0_scalar_unit : ((5:ZMod 17)^2-3*7^2) ≠ 0 := by decide +kernel

def row1Branch : F[X] := X^4*T +X^4 +14*X^2*T +14*X^2 +13*T +13
def row1Projection : F[X] := 9*X^2 +7
theorem row1_degree : row1Branch.natDegree=4 := by
  unfold row1Branch T
  compute_degree!
def row1Derivative : F[X] := 4*X^3*T +4*X^3 +11*X*T +11*X
theorem row1_derivative : row1Branch.derivative = 4*X^3*T +4*X^3 +28*X*T +28*X := by
  simp [row1Branch,T,derivative_mul,derivative_add,derivative_pow,derivative_X,C_ofNat]
  ring
def row1derivativeA : F[X] := 7*X^2*T +10*X^2 +2*T +15
def row1derivativeB : F[X] := 11*X^3*T +6*X^3
theorem row1_derivative_bezout : row1derivativeA*row1Branch+row1derivativeB*row1Branch.derivative=1 := by
  rw [row1_derivative]
  unfold row1derivativeA row1derivativeB row1Branch
  linear_combination (51*X^6 +408*X^4 +119*X^2 +26)*T_square+(5*X^6*T +11*X^6 +43*X^4*T +91*X^4 +27*X^2*T +41*X^2 +13*T +16)*seventeen_zero
theorem row1_separable : row1Branch.Separable := by
  rw [separable_def]
  exact ⟨row1derivativeA,row1derivativeB,row1_derivative_bezout⟩
def row1projectionA : F[X] := 2*T +15
def row1projectionB : F[X] := 9*X^2
theorem row1_projection_bezout : row1projectionA*row1Branch+row1projectionB*row1Projection=1 := by
  unfold row1projectionA row1projectionB row1Branch row1Projection
  linear_combination (2*X^4 +28*X^2 +26)*T_square+(X^4*T +6*X^4 +14*X^2*T +21*X^2 +13*T +16)*seventeen_zero
theorem row1_projection_disjoint : IsCoprime row1Branch row1Projection := by
  exact ⟨row1projectionA,row1projectionB,row1_projection_bezout⟩
theorem row1_conic_nonsingular_coefficients : (1:ZMod 17)≠0 ∧ (9:ZMod 17)≠0 ∧ (7:ZMod 17)≠0 := by decide +kernel
theorem row1_scalar_unit : ((14:ZMod 17)^2-3*14^2) ≠ 0 := by decide +kernel

def row2Branch : F[X] := X^4*T +X^4 +5*X^2*T +5*X^2 +4*T +4
def row2Projection : F[X] := 8*X^2 +6
theorem row2_degree : row2Branch.natDegree=4 := by
  unfold row2Branch T
  compute_degree!
def row2Derivative : F[X] := 4*X^3*T +4*X^3 +10*X*T +10*X
theorem row2_derivative : row2Branch.derivative = 4*X^3*T +4*X^3 +10*X*T +10*X := by
  simp [row2Branch,T,derivative_mul,derivative_add,derivative_pow,derivative_X,C_ofNat]
  ring
def row2derivativeA : F[X] := 11*X^2*T +6*X^2 +15*T +2
def row2derivativeB : F[X] := 10*X^3*T +7*X^3
theorem row2_derivative_bezout : row2derivativeA*row2Branch+row2derivativeB*row2Branch.derivative=1 := by
  rw [row2_derivative]
  unfold row2derivativeA row2derivativeB row2Branch
  linear_combination (51*X^6 +170*X^4 +119*X^2 +60)*T_square+(5*X^6*T +11*X^6 +16*X^4*T +36*X^4 +9*X^2*T +23*X^2 +4*T +11)*seventeen_zero
theorem row2_separable : row2Branch.Separable := by
  rw [separable_def]
  exact ⟨row2derivativeA,row2derivativeB,row2_derivative_bezout⟩
def row2projectionA : F[X] := 15*T +2
def row2projectionB : F[X] := 9*X^2
theorem row2_projection_bezout : row2projectionA*row2Branch+row2projectionB*row2Projection=1 := by
  unfold row2projectionA row2projectionB row2Branch row2Projection
  linear_combination (15*X^4 +75*X^2 +60)*T_square+(X^4*T +7*X^4 +5*X^2*T +17*X^2 +4*T +11)*seventeen_zero
theorem row2_projection_disjoint : IsCoprime row2Branch row2Projection := by
  exact ⟨row2projectionA,row2projectionB,row2_projection_bezout⟩
theorem row2_conic_nonsingular_coefficients : (8:ZMod 17)≠0 ∧ (8:ZMod 17)≠0 ∧ (6:ZMod 17)≠0 := by decide +kernel
theorem row2_scalar_unit : ((5:ZMod 17)^2-3*5^2) ≠ 0 := by decide +kernel

def row3Branch : F[X] := 15*X^4*T +X^4 +11*X^2*T +3*X^2 +8*T +13
def row3Projection : F[X] := 8*X^2 +7
theorem row3_degree : row3Branch.natDegree=4 := by
  unfold row3Branch T
  compute_degree!
def row3Derivative : F[X] := 9*X^3*T +4*X^3 +5*X*T +6*X
theorem row3_derivative : row3Branch.derivative = 60*X^3*T +4*X^3 +22*X*T +6*X := by
  simp [row3Branch,T,derivative_mul,derivative_add,derivative_pow,derivative_X,C_ofNat]
  ring
def row3derivativeA : F[X] := X^2*T +9*X^2 +7*T +12
def row3derivativeB : F[X] := 4*X^3*T +2*X^3
theorem row3_derivative_bezout : row3derivativeA*row3Branch+row3derivativeB*row3Branch.derivative=1 := by
  rw [row3_derivative]
  unfold row3derivativeA row3derivativeB row3Branch
  linear_combination (255*X^6 +204*X^4 +85*X^2 +56)*T_square+(16*X^6*T +46*X^6 +21*X^4*T +39*X^4 +14*X^2*T +24*X^2 +11*T +19)*seventeen_zero
theorem row3_separable : row3Branch.Separable := by
  rw [separable_def]
  exact ⟨row3derivativeA,row3derivativeB,row3_derivative_bezout⟩
def row3projectionA : F[X] := 7*T +12
def row3projectionB : F[X] := 8*X^2
theorem row3_projection_bezout : row3projectionA*row3Branch+row3projectionB*row3Projection=1 := by
  unfold row3projectionA row3projectionB row3Branch row3Projection
  linear_combination (105*X^4 +77*X^2 +56)*T_square+(11*X^4*T +23*X^4 +9*X^2*T +19*X^2 +11*T +19)*seventeen_zero
theorem row3_projection_disjoint : IsCoprime row3Branch row3Projection := by
  exact ⟨row3projectionA,row3projectionB,row3_projection_bezout⟩
theorem row3_conic_nonsingular_coefficients : (1:ZMod 17)≠0 ∧ (8:ZMod 17)≠0 ∧ (7:ZMod 17)≠0 := by decide +kernel
theorem row3_scalar_unit : ((14:ZMod 17)^2-3*6^2) ≠ 0 := by decide +kernel

end ArithCoh.Parshin.SourceChannelSeventeen.Residue
