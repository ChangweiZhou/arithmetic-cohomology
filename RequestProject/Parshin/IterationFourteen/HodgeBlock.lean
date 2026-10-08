import RequestProject.Parshin.IterationFourteen.EllipticQuotients
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace ArithCoh.Parshin.IterationFourteen
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Orthogonality is derived from an actual isometry and its eigenspaces,
not supplied as a diagonal-Gram hypothesis. -/
theorem opposite_eigenspaces_orthogonal (s : E ≃ₗᵢ[ℂ] E) (a b : E)
    (ha : s a= -a) (hb : s b=b) : inner ℂ a b=0 := by
  have h := s.inner_map_map a b
  rw [ha,hb,inner_neg_left] at h
  linear_combination -h/2

def regularFrame (a b : E) : Fin 2 → E := ![(-2:ℂ) • a,-a-b]
def regularGram (a b : E) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => inner ℂ (regularFrame a b i) (regularFrame a b j)

theorem regularGram_matrix (a b : E) (hab : inner ℂ a b=0) :
    regularGram a b=!![4*inner ℂ a a,2*inner ℂ a a;
      2*inner ℂ a a,inner ℂ a a+inner ℂ b b] := by
  have hba : inner ℂ b a=0 := by
    rw [← inner_conj_symm b a,hab]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp [regularGram,regularFrame] <;>
    simp only [inner_smul_left,inner_smul_right,
      inner_neg_left,inner_neg_right,inner_sub_left,inner_sub_right,hab,hba,
      map_neg,map_ofNat,mul_zero,zero_mul] <;> ring

theorem regularGram_det (a b : E) (hab : inner ℂ a b=0) :
    (regularGram a b).det=4*inner ℂ a a*inner ℂ b b := by
  rw [regularGram_matrix a b hab,Matrix.det_fin_two]
  simp
  ring

theorem norm_two_pullback {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (P : F →ₗ[ℂ] E) (xi : F) (eta : E)
    (hP : ∀ f : F, ‖P f‖^2=2*‖f‖^2) (heta : P xi=(2:ℂ) • eta) :
    ‖eta‖^2=‖xi‖^2/2 := by
  have h := hP xi
  rw [heta,norm_smul] at h
  norm_num at h
  nlinarith

/-- Finite Hermitian theorem from degree-two norm scaling and involution
isometry. The geometric maps and their Hodge isometry are explicit inputs;
this theorem does not construct analytic forms on the normalization. -/
theorem elliptic_gram_from_pullbacks
    {P M : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (plus : P →ₗ[ℂ] E) (minus : M →ₗ[ℂ] E)
    (xiPlus : P) (xiMinus : M) (eta0 eta1 : E) (s : E ≃ₗᵢ[ℂ] E)
    (hplus : ∀ f : P, ‖plus f‖^2=2*‖f‖^2)
    (hminus : ∀ f : M, ‖minus f‖^2=2*‖f‖^2)
    (heplus : plus xiPlus=(2:ℂ) • eta1)
    (heminus : minus xiMinus=(2:ℂ) • eta0)
    (he0 : s eta0= -eta0) (he1 : s eta1=eta1) :
    (regularGram eta0 eta1).det=(‖xiPlus‖^2*‖xiMinus‖^2:ℝ) := by
  rw [regularGram_det eta0 eta1 (opposite_eigenspaces_orthogonal s _ _ he0 he1)]
  have h0 := norm_two_pullback minus xiMinus eta0 hminus heminus
  have h1 := norm_two_pullback plus xiPlus eta1 hplus heplus
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  rw [← RCLike.ofReal_pow,← RCLike.ofReal_pow]
  rw [h0,h1]
  push_cast
  ring
  simp [RCLike.ofReal_eq_complex_ofReal,mul_comm]

end ArithCoh.Parshin.IterationFourteen
