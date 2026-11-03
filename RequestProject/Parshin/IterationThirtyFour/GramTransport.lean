import RequestProject.Parshin.IterationThirtyFour.ResidueJacobian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFour
variable {R : Type*} [CommRing R]

def frameScale (z : R) (j : ℕ) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![z^(4*j+3),z^(4*j+4),z^(4*j+3)]
def transportedGram (z : R) (j : ℕ) (G : Matrix (Fin 3) (Fin 3) R) :=
  (frameScale z j).transpose*G*frameScale z j

theorem frame_determinant (z : R) (j : ℕ) : (frameScale z j).det=z^(12*j+10) := by
  calc
    _=z^(4*j+3)*z^(4*j+4)*z^(4*j+3) := by
      simp [frameScale,Matrix.det_diagonal,Fin.prod_univ_succ]
      ring
    _=_ := by rw [← pow_add,← pow_add];congr 1;omega

/-- Actual determinant of an actual transported matrix, not a stipulated norm. -/
theorem gram_determinant_transport (z : R) (j : ℕ) (G : Matrix (Fin 3) (Fin 3) R) :
    (transportedGram z j G).det=z^(24*j+20)*G.det := by
  unfold transportedGram
  simp only [Matrix.det_mul,Matrix.det_transpose,frame_determinant]
  have he : (z^(12*j+10))^2=z^(24*j+20) := by rw [←pow_mul];congr 1;omega
  calc
    _=(z^(12*j+10))^2*G.det := by ring
    _=_ := by rw [he]

theorem gram_log_transport (z : ℝ) (j : ℕ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hz : 0<z) (hG : 0<G.det) :
    Real.log (transportedGram z j G).det=(24*(j:ℝ)+20)*Real.log z+Real.log G.det := by
  rw [gram_determinant_transport,Real.log_mul (pow_ne_zero _ hz.ne') hG.ne',Real.log_pow]
  push_cast
  ring

theorem gram_reciprocal_log (z : ℝ) (j : ℕ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hz : 0<z) (hG : 0<G.det) :
    Real.log (transportedGram z j G).det=
      -(6*(j:ℝ)+5)*Real.log (z⁻¹^4)+Real.log G.det := by
  rw [gram_log_transport z j G hz hG,Real.log_pow,Real.log_inv]
  ring

/-- Positive normalized cycle growth yields a bounded height residual.
The normalized Gram inequalities are explicit analytic inputs. -/
theorem gram_height_residual (z : ℝ) (j : ℕ) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hz : 0<z) (ht : 1<z⁻¹^4) (c₁ c₂ : ℝ) (hc₁ : 0<c₁) (hc₂ : 0<c₂)
    (hlo : c₁*Real.log (z⁻¹^4)≤G.det) (hhi : G.det≤c₂*Real.log (z⁻¹^4)) :
    -(1/2)*Real.log c₂≤
      -(1/2)*Real.log (transportedGram z j G).det-
        (3*(j:ℝ)+5/2)*Real.log (z⁻¹^4)+(1/2)*Real.log (Real.log (z⁻¹^4)) ∧
    -(1/2)*Real.log (transportedGram z j G).det-
        (3*(j:ℝ)+5/2)*Real.log (z⁻¹^4)+(1/2)*Real.log (Real.log (z⁻¹^4))≤
      -(1/2)*Real.log c₁ := by
  have hlog : 0<Real.log (z⁻¹^4) := Real.log_pos ht
  have hG : 0<G.det := lt_of_lt_of_le (mul_pos hc₁ hlog) hlo
  have hl := Real.log_le_log (mul_pos hc₁ hlog) hlo
  have hh := Real.log_le_log hG hhi
  rw [Real.log_mul hc₁.ne' hlog.ne'] at hl
  rw [Real.log_mul hc₂.ne' hlog.ne'] at hh
  rw [gram_reciprocal_log z j G hz hG]
  constructor <;> nlinarith
end ArithCoh.Parshin.IterationThirtyFour
