import RequestProject.Parshin.PrymKernelComparison.Metrics
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
noncomputable section
open scoped ComplexOrder MatrixOrder
namespace ArithCoh.Parshin.PrymKernelComparison

/-- The determinant gain for adding a positive semidefinite matrix to the
identity follows from actual spectral diagonalization. -/
theorem one_le_det_identity_add {s : ℕ} (A : Matrix (Fin s) (Fin s) ℂ)
    (hA : A.PosSemidef) : 1 ≤ (1+A).det := by
  have he : (1+A).det = ∏ i, ((1:ℂ)+(hA.isHermitian.eigenvalues i : ℂ)) := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℂ _ hA.isHermitian.eigenvectorUnitary),
      ← map_add]
    simp only [Unitary.conjStarAlgAut_apply,Matrix.det_mul]
    have hu := congrArg Matrix.det
      (Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary)
    simp only [Matrix.det_mul,Matrix.det_one] at hu
    simp only [Unitary.coe_star] at hu
    rw [mul_right_comm,hu,one_mul]
    rw [←Matrix.diagonal_one,Matrix.diagonal_add,Matrix.det_diagonal]
    rfl
  rw [he]
  exact Finset.one_le_prod Finset.univ fun i => by
    have h := hA.eigenvalues_nonneg i
    exact le_add_of_nonneg_right (by exact_mod_cast h)

/-- Whitening is proved using a square root factor of the original metric.
No replacement of the prescribed metric is made. -/
theorem det_le_det_add_posSemidef {s : ℕ}
    (H A : Matrix (Fin s) (Fin s) ℂ) (hH : H.PosDef) (hA : A.PosSemidef) :
    H.det ≤ (H+A).det := by
  obtain ⟨S,hS,hfac⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hH.isStrictlyPositive
  have hs := (Matrix.isUnit_iff_isUnit_det S).mp hS
  let N := S⁻¹.conjTranspose * A * S⁻¹
  have hn : N.PosSemidef := hA.conjTranspose_mul_mul_same S⁻¹
  have hw : S⁻¹.conjTranspose * (H+A) * S⁻¹ = 1+N := by
    rw [hfac]
    simp only [Matrix.star_eq_conjTranspose,Matrix.mul_add,Matrix.add_mul,N]
    congr 1
    calc
      S⁻¹.conjTranspose * (S.conjTranspose*S) * S⁻¹ =
        (S*S⁻¹).conjTranspose*(S*S⁻¹) := by
          simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = 1 := by simp [Matrix.mul_nonsing_inv _ hs]
  have hd : (H+A).det = H.det*(1+N).det := by
    have hh := congrArg Matrix.det hw
    have hfacdet : H.det = S.conjTranspose.det*S.det := by
      rw [hfac,Matrix.star_eq_conjTranspose,Matrix.det_mul]
    have hl : S.det*S⁻¹.det = 1 := by
      rw [←Matrix.det_mul,Matrix.mul_nonsing_inv _ hs,Matrix.det_one]
    have hr : S.conjTranspose.det*S⁻¹.conjTranspose.det = 1 := by
      rw [←Matrix.det_mul,←Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ hs]
      simp
    simp only [Matrix.det_mul] at hh
    rw [hfacdet]
    calc
      (H+A).det = (S.conjTranspose.det*S.det)*
        (S⁻¹.conjTranspose.det*(H+A).det*S⁻¹.det) := by
          calc
            _ = (H+A).det * (S.det*S⁻¹.det) *
              (S.conjTranspose.det*S⁻¹.conjTranspose.det) := by rw [hl,hr]; ring
            _ = _ := by ring
      _ = (S.conjTranspose.det*S.det)*(1+N).det := by rw [hh]
  rw [hd]
  exact le_mul_of_one_le_right (le_of_lt hH.det_pos) (one_le_det_identity_add N hn)

theorem kernel_det_ratio_one_le {r s : ℕ}
    (HP : Matrix (Fin r) (Fin r) ℂ) (HW : Matrix (Fin s) (Fin s) ℂ)
    (T : Matrix (Fin r) (Fin s) ℂ) (hP : HP.PosDef) (hW : HW.PosDef) :
    1 ≤ (graphGram HP HW T).det.re / HW.det.re := by
  have h := det_le_det_add_posSemidef HW (T.conjTranspose*HP*T) hW
    (hP.posSemidef.conjTranspose_mul_mul_same T)
  have hp : 0 < HW.det.re := (RCLike.pos_iff.mp hW.det_pos).1
  have hh : HW.det.re ≤ (graphGram HP HW T).det.re := (RCLike.le_iff_re_im.mp h).1
  exact (le_div_iff₀ hp).mpr (by simpa using hh)

def kernelGain {r s : ℕ} (HP : Matrix (Fin r) (Fin r) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ) (T : Matrix (Fin r) (Fin s) ℂ) : ℝ :=
  Real.log ((graphGram HP HW T).det.re / HW.det.re) / 2

theorem kernelGain_nonneg {r s : ℕ}
    (HP : Matrix (Fin r) (Fin r) ℂ) (HW : Matrix (Fin s) (Fin s) ℂ)
    (T : Matrix (Fin r) (Fin s) ℂ) (hP : HP.PosDef) (hW : HW.PosDef) :
    0 ≤ kernelGain HP HW T := by
  exact div_nonneg (Real.log_nonneg (kernel_det_ratio_one_le HP HW T hP hW)) (by norm_num)

end ArithCoh.Parshin.PrymKernelComparison
