import RequestProject.Parshin.PrymKernelComparison.QuotientMetric
import RequestProject.Parshin.Horikawa.SymmetricSquare
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Rank-three symmetric quotient metric: explicit least-energy lifts of
six quotient generators inside nine tensor coordinates. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open ArithCoh.Parshin.PrymKernelComparison
namespace ArithCoh.Parshin.PicardDelignePetri

def tensorGram (a b c : ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.diagonal ![a*a,a*b,a*c,a*b,b*b,b*c,a*c,b*c,c*c]
def symmetricGram (a b c : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal ![a*a,a*b/2,a*c/2,b*b,b*c/2,c*c]
def symmetricLift : Matrix (Fin 9) (Fin 6) ℂ :=
  !![1,0,0,0,0,0; 0,1/2,0,0,0,0; 0,0,1/2,0,0,0;
     0,1/2,0,0,0,0; 0,0,0,1,0,0; 0,0,0,0,1/2,0;
     0,0,1/2,0,0,0; 0,0,0,0,1/2,0; 0,0,0,0,0,1]
def symmetricQuotient : Matrix (Fin 6) (Fin 9) ℂ :=
  !![1,0,0,0,0,0,0,0,0; 0,1,0,1,0,0,0,0,0;
     0,0,1,0,0,0,1,0,0; 0,0,0,0,1,0,0,0,0;
     0,0,0,0,0,1,0,1,0; 0,0,0,0,0,0,0,0,1]

theorem lift_section : symmetricQuotient*symmetricLift=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [symmetricQuotient,symmetricLift,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.one_apply]

theorem lift_normal (a b c : ℂ) :
    tensorGram a b c*symmetricLift=symmetricQuotient.conjTranspose*symmetricGram a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensorGram,symmetricGram,Matrix.diagonal_mul,Matrix.mul_diagonal,
      symmetricLift,symmetricQuotient,Matrix.conjTranspose_apply] <;> ring

lemma lift_maps_to (y : Fin 6 → ℂ) :
    symmetricQuotient *ᵥ (symmetricLift *ᵥ y)=y := by
  rw [Matrix.mulVec_mulVec,lift_section,Matrix.one_mulVec]

lemma lift_energy (a b c : ℂ) (y : Fin 6 → ℂ) :
    energy (tensorGram a b c) (symmetricLift *ᵥ y)=energy (symmetricGram a b c) y := by
  unfold energy
  rw [Matrix.mulVec_mulVec,lift_normal,←Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star,lift_maps_to]

/-- Positivity gives the genuine quotient norm, rather than defining it by
its intended determinant. -/
theorem quotient_energy_isLeast (a b c : ℂ) (hH : (tensorGram a b c).PosDef)
    (y : Fin 6 → ℂ) :
    IsLeast (energy (tensorGram a b c) '' {x | symmetricQuotient *ᵥ x=y})
      (energy (symmetricGram a b c) y) := by
  constructor
  · exact ⟨symmetricLift *ᵥ y,lift_maps_to y,lift_energy a b c y⟩
  · rintro z ⟨x,hx,rfl⟩
    let l := symmetricLift *ᵥ y
    have hl : symmetricQuotient *ᵥ l=y := lift_maps_to y
    have hk : symmetricQuotient *ᵥ (x-l)=0 := by rw [Matrix.mulVec_sub,hx,hl,sub_self]
    have hn : tensorGram a b c *ᵥ l=
        symmetricQuotient.conjTranspose *ᵥ (symmetricGram a b c *ᵥ y) := by
      dsimp [l]
      rw [Matrix.mulVec_mulVec,lift_normal,←Matrix.mulVec_mulVec]
    have ho := kernel_normal_orthogonal symmetricQuotient (tensorGram a b c)
      l (x-l) (symmetricGram a b c *ᵥ y) hk hn
    have he := energy_pythagoras _ hH.isHermitian l (x-l) ho
    have hp : 0≤energy (tensorGram a b c) (x-l) :=
      (RCLike.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg (x-l))).1
    have hsum : l+(x-l)=x := by abel
    rw [hsum] at he
    rw [←lift_energy a b c y]
    change energy (tensorGram a b c) l≤energy (tensorGram a b c) x
    linarith

/-- Three off-diagonal minimum-energy lifts each supply one factor of 1/2. -/
theorem symmetric_gram_det (a b c : ℂ) :
    (symmetricGram a b c).det=(a*b*c)^4/8 := by
  simp [symmetricGram,Matrix.det_diagonal,Fin.prod_univ_succ]
  ring

/-- The determinant formula transports under an actual rank-three change
of basis and its six-dimensional symmetric-square matrix. -/
theorem symmetric_gram_transport (A G : Matrix (Fin 3) (Fin 3) ℂ)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (hH : H.det=G.det^4/8) :
    ((Horikawa.symmetricSquare A).conjTranspose*H*Horikawa.symmetricSquare A).det=
      (A.conjTranspose*G*A).det^4/8 := by
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,Horikawa.symmetric_square_det,hH,star_pow]
  ring

/-- Ratio of determinant-line norms in an identified Petri product frame.
Geometric identification of that frame is not asserted here. -/
def petriNorm (g₁ g₂ : ℝ) : ℝ := Real.sqrt g₂/Real.sqrt (g₁^4/8)

theorem petri_norm_formula (g₁ g₂ : ℝ) :
    petriNorm g₁ g₂=Real.sqrt 8*Real.sqrt g₂/g₁^2 := by
  unfold petriNorm
  rw [Real.sqrt_div,show g₁^4=(g₁^2)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg g₁)]
  · simp only [div_eq_mul_inv,inv_inv,mul_inv_rev]
    ring
  · positivity

lemma sqrt_eight : Real.sqrt 8=2*Real.sqrt 2 := by
  rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num

theorem petri_norm_source_formula (g₁ g₂ : ℝ) :
    petriNorm g₁ g₂=(2*Real.sqrt 2)*Real.sqrt g₂/g₁^2 := by
  rw [petri_norm_formula,sqrt_eight]

theorem petri_norm_positive {g₁ g₂ : ℝ} (h₁ : 0<g₁) (h₂ : 0<g₂) :
    0<petriNorm g₁ g₂ := by
  unfold petriNorm
  exact div_pos (Real.sqrt_pos.2 h₂) (Real.sqrt_pos.2 (div_pos (pow_pos h₁ _) (by norm_num)))

end ArithCoh.Parshin.PicardDelignePetri
