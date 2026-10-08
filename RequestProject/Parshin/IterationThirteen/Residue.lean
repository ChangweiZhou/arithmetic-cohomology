import RequestProject.Parshin.IterationThirteen.TransverseNode
import Mathlib.Analysis.Complex.Norm

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirteen

def tangentAlpha {K : Type*} [Field K] (w : K) : K := (1+w)/2
def branchCoefficient {K : Type*} [Field K] (w : K) : K :=
  tangentAlpha w/(5*(2-tangentAlpha w))

def tangentGradientTrace {R : Type*} [CommRing R] (a : R) : Polynomial R :=
  nodeDy (1+Polynomial.C a*Polynomial.X) (1+Polynomial.X) 1

theorem actual_tangent_trace {R : Type*} [CommRing R] (a : R) :
    tangentGradientTrace a=Polynomial.C (5*(2-a))*Polynomial.X+
      Polynomial.C (12-a^2-2*a)*Polynomial.X^2+4*Polynomial.X^3 := by
  unfold tangentGradientTrace nodeDy
  simp only [map_mul,map_sub,map_pow,map_ofNat]
  ring

theorem actual_tangent_gradient_coefficient {R : Type*} [CommRing R] (a : R) :
    (tangentGradientTrace a).coeff 1=5*(2-a) := by
  rw [actual_tangent_trace]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]
  norm_num

theorem branchCoefficient_actual_jet {K : Type*} [Field K] (w : K) :
    branchCoefficient w=tangentAlpha w/(tangentGradientTrace (tangentAlpha w)).coeff 1 := by
  rw [actual_tangent_gradient_coefficient]
  rfl

variable {K : Type*} [Field K] [CharZero K]

theorem tangent_quadratic {w : K} (hw : w^2= -3) :
    (tangentAlpha w)^2-tangentAlpha w+1=0 := by
  unfold tangentAlpha
  linear_combination hw/4

theorem tangent_denominator_ne_zero {w : K} (hw : w^2= -3) :
    2-tangentAlpha w≠0 := by
  intro h
  have heq : w=3 := by
    unfold tangentAlpha at h
    linear_combination -2*h
  rw [heq] at hw
  norm_num at hw

/-- Exact branch coefficient from the tangent-cone expression. Its
identification with a differential's Laurent residue on the normalization
is not built into this definition. -/
theorem branchCoefficient_formula {w : K} (hw : w^2= -3) :
    branchCoefficient w=w/15 := by
  have hn := tangent_denominator_ne_zero hw
  unfold branchCoefficient
  field_simp [hn]
  unfold tangentAlpha
  linear_combination (5/2)*hw

theorem branchCoefficient_square {w : K} (hw : w^2= -3) :
    (branchCoefficient w)^2= -1/75 := by
  rw [branchCoefficient_formula hw,div_pow,hw]
  norm_num

theorem branchCoefficient_normSq {w : ℂ} (hw : w^2= -3) :
    Complex.normSq (branchCoefficient w)=1/75 := by
  have hn := congrArg norm hw
  norm_num only [norm_pow,norm_neg,Complex.norm_ofNat] at hn
  rw [branchCoefficient_formula hw,Complex.normSq_div,Complex.normSq_eq_norm_sq,hn]
  norm_num

end ArithCoh.Parshin.IterationThirteen
