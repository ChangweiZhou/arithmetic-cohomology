import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ArithCoh.Parshin.CycleGeometry.Descent
variable {K : Type*} [Field K] [CharZero K]
variable (η : K) [Fact (∀ r : K, r^2 ≠ η+0*r)]
abbrev L := QuadraticAlgebra K η 0

def twist : WeierstrassCurve K := ⟨0,0,0,9*η^2,0⟩

theorem twist_discriminant : (twist η).Δ= -64*(9*η^2)^3 := by
  simp [twist,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem twist_smooth (hη : η ≠ 0) : (twist η).Δ ≠ 0 := by
  rw [twist_discriminant]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hη)))

theorem invariant_x_coordinate (x : L η) (hx : star x=x) : x.im=0 := by
  have h := congrArg QuadraticAlgebra.im hx
  simp only [QuadraticAlgebra.im_star] at h
  linear_combination (-1/2:K)*h

theorem anti_y_coordinate (y : L η) (hy : star y= -y) : y.re=0 := by
  have h := congrArg QuadraticAlgebra.re hy
  simp only [QuadraticAlgebra.re_star,zero_mul,add_zero,QuadraticAlgebra.re_neg] at h
  linear_combination (1/2:K)*h

def descendedX (x : L η) : K := η*x.re
def descendedY (y : L η) : K := η^2*y.im

theorem descended_equation (x y : L η) (hx : star x=x) (hy : star y= -y)
    (he : y^2=x^3+9*x) :
    (descendedY η y)^2=(descendedX η x)^3+9*η^2*descendedX η x := by
  have hi := invariant_x_coordinate η x hx
  have hr := anti_y_coordinate η y hy
  have hbase : η*y.im^2=x.re^3+9*x.re := by
    have h := congrArg QuadraticAlgebra.re he
    simpa [pow_succ,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,hi,hr,mul_assoc] using h
  unfold descendedY descendedX
  linear_combination η^3*hbase

/-- Genuine point over the base field obtained by quadratic-coordinate descent;
this does not assume the desired point already belongs to the twist. -/
def descendedPoint (hη : η ≠ 0) (x y : L η) (hx : star x=x) (hy : star y= -y)
    (he : y^2=x^3+9*x) : (twist η).toAffine.Point :=
  .some ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (twist_smooth η hη)).mp
    (by rw [WeierstrassCurve.Affine.equation_iff]; simpa [twist] using descended_equation η x y hx hy he))

theorem constant_anti_ordinate_zero (x y : K) (hy : y= -y) : y=0 := by
  linear_combination (1/2:K)*hy

def constantCurve : WeierstrassCurve K := ⟨0,0,0,9,0⟩

theorem actual_constant_anti_two_torsion [DecidableEq K] (x y : K)
    (h : (constantCurve (K:=K)).toAffine.Nonsingular x y) (hy : y= -y) :
    (.some h : (constantCurve (K:=K)).toAffine.Point)+(WeierstrassCurve.Affine.Point.some h)=0 := by
  classical
  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
  simpa [constantCurve,WeierstrassCurve.Affine.negY] using hy
end ArithCoh.Parshin.CycleGeometry.Descent
