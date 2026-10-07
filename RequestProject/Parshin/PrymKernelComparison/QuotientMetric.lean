import RequestProject.Parshin.PrymKernelComparison.Metrics

set_option autoImplicit false
noncomputable section
open scoped ComplexOrder
open Matrix
namespace ArithCoh.Parshin.PrymKernelComparison

def energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  (star x ⬝ᵥ (H *ᵥ x)).re

def quotientLift {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (y : Fin r → ℂ) : Fin n → ℂ :=
  (H⁻¹*A.conjTranspose*(A*H⁻¹*A.conjTranspose)⁻¹) *ᵥ y

theorem quotientLift_maps_to {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (y : Fin r → ℂ)
    (hQ : IsUnit (A*H⁻¹*A.conjTranspose)) :
    A *ᵥ quotientLift A H y = y := by
  simp only [quotientLift,Matrix.mulVec_mulVec,←Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ),Matrix.one_mulVec]

theorem quotientLift_normal_equation {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (y : Fin r → ℂ) (hH : IsUnit H) :
    H *ᵥ quotientLift A H y =
      A.conjTranspose *ᵥ ((A*H⁻¹*A.conjTranspose)⁻¹ *ᵥ y) := by
  simp only [quotientLift,Matrix.mulVec_mulVec,←Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH),Matrix.one_mul]

theorem kernel_normal_orthogonal {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (l z : Fin n → ℂ) (q : Fin r → ℂ)
    (hz : A *ᵥ z = 0) (hnormal : H *ᵥ l = A.conjTranspose *ᵥ q) :
    star z ⬝ᵥ (H *ᵥ l) = 0 := by
  rw [hnormal,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star,hz]
  simp

theorem hermitian_energy_cross {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (l z : Fin n → ℂ) :
    star l ⬝ᵥ (H *ᵥ z) = star (star z ⬝ᵥ (H *ᵥ l)) := by
  rw [star_dotProduct,Matrix.star_mulVec,hH.eq,←Matrix.dotProduct_mulVec]

theorem energy_pythagoras {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (l z : Fin n → ℂ)
    (hz : star z ⬝ᵥ (H *ᵥ l) = 0) :
    energy H (l+z) = energy H l + energy H z := by
  have hz' := hermitian_energy_cross H hH l z
  rw [hz,star_zero] at hz'
  simp [energy,star_add,Matrix.mulVec_add,dotProduct_add,add_dotProduct,hz,hz']

/-- This is the minimum over all lifts, proved by orthogonality and positive
energy of the difference. The quotient metric is not defined by the answer. -/
theorem quotientLift_minimizes {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (y : Fin r → ℂ)
    (hH : H.PosDef) (hQ : IsUnit (A*H⁻¹*A.conjTranspose))
    (x : Fin n → ℂ) (hx : A *ᵥ x = y) :
    energy H (quotientLift A H y) ≤ energy H x := by
  let l := quotientLift A H y
  have hl : A *ᵥ l = y := quotientLift_maps_to A H y hQ
  have hz : A *ᵥ (x-l) = 0 := by rw [Matrix.mulVec_sub,hx,hl,sub_self]
  have ho := kernel_normal_orthogonal A H l (x-l)
    ((A*H⁻¹*A.conjTranspose)⁻¹ *ᵥ y) hz
    (quotientLift_normal_equation A H y hH.isUnit)
  have he := energy_pythagoras H hH.isHermitian l (x-l) ho
  have hn : 0 ≤ energy H (x-l) :=
    (RCLike.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg (x-l))).1
  have hlx : l+(x-l) = x := by abel
  rw [hlx] at he
  change energy H l ≤ energy H x
  linarith

theorem quotientLift_energy {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (y : Fin r → ℂ)
    (hH : IsUnit H) (hQ : IsUnit (A*H⁻¹*A.conjTranspose)) :
    energy H (quotientLift A H y) = energy (A*H⁻¹*A.conjTranspose)⁻¹ y := by
  unfold energy
  rw [quotientLift_normal_equation A H y hH,Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose,star_star,quotientLift_maps_to A H y hQ]

/-- The displayed inverse cometric is the actual least lift energy. -/
theorem quotient_energy_isLeast {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (y : Fin r → ℂ)
    (hH : H.PosDef) (hQ : IsUnit (A*H⁻¹*A.conjTranspose)) :
    IsLeast (energy H '' {x | A *ᵥ x = y}) (energy (A*H⁻¹*A.conjTranspose)⁻¹ y) := by
  constructor
  · exact ⟨quotientLift A H y,quotientLift_maps_to A H y hQ,
      quotientLift_energy A H y hH.isUnit hQ⟩
  · rintro z ⟨x,hx,rfl⟩
    rw [←quotientLift_energy A H y hH.isUnit hQ]
    exact quotientLift_minimizes A H y hH hQ x hx

end ArithCoh.Parshin.PrymKernelComparison
