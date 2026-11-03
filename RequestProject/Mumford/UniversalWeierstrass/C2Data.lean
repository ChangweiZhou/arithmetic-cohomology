import RequestProject.Mumford.UniversalWeierstrass.C2Weights
import RequestProject.Infrastructure.SingularLocus

/-!
# Data for the localized `c₂` of the Weierstrass family

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §16 and the committed receipt.

The partial derivatives `F_x = 3x² + 2a₂x + a₄ − a₁y` and `F_y = 2y + a₁x + a₃` of the affine
equation. Multiplication by them is computed in the basis `m = (1, x, x², y, xy, x²y)` of
`O(D₊Z)/(H)`: `F · m_j = ∑_i M_{ij} m_i + H·q_j`.

The matrices were found with a computer algebra system (Macaulay2, `fittingIdeal`/`mingens`),
and each identity is **checked here in Lean**. Nothing is assumed from the computation.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- `F_x` (the `x`-derivative of the affine equation). -/
def FxZ : ZRing W := 3 * xZ W ^ 2 + 2 * cZ W W.a₂ * xZ W + cZ W W.a₄ - cZ W W.a₁ * yZ W

/-- `F_y` (minus the `y`-derivative of the affine equation). -/
def FyZ : ZRing W := 2 * yZ W + cZ W W.a₁ * xZ W + cZ W W.a₃

/-- Multiplication by `F_x`, reduced mod `H`, in the monomial basis. -/
def MxZ : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of ![![((W.a₄)), (6*(W.a₆)), (4*(W.a₂)*(W.a₆)), (-3*(W.a₁)*(W.a₆)), (-2*(W.a₁)*(W.a₂)*(W.a₆) - 9*(W.a₃)*(W.a₆)), (-3*(W.a₁)^2*(W.a₃)*(W.a₆) - 4*(W.a₁)*(W.a₄)*(W.a₆) - 12*(W.a₂)*(W.a₃)*(W.a₆))],
    ![(2*(W.a₂)), (4*(W.a₄)), (2*(W.a₂)*(W.a₄) + 6*(W.a₆)), (-2*(W.a₁)*(W.a₄)), (-(W.a₁)*(W.a₂)*(W.a₄) - 3*(W.a₁)*(W.a₆) - 6*(W.a₃)*(W.a₄)), (-2*(W.a₁)^2*(W.a₃)*(W.a₄) - 2*(W.a₁)*(W.a₂)*(W.a₆) - 2*(W.a₁)*(W.a₄)^2 - 7*(W.a₂)*(W.a₃)*(W.a₄) - 9*(W.a₃)*(W.a₆))],
    ![(3), (2*(W.a₂)), (4*(W.a₄)), (-(W.a₁)*(W.a₂)), (-2*(W.a₁)*(W.a₄) - 3*(W.a₂)*(W.a₃)), (-(W.a₁)^2*(W.a₂)*(W.a₃) - (W.a₁)*(W.a₂)*(W.a₄) - 3*(W.a₁)*(W.a₆) - 2*(W.a₂)^2*(W.a₃) - 6*(W.a₃)*(W.a₄))],
    ![(-(W.a₁)), (-3*(W.a₃)), (-2*(W.a₂)*(W.a₃)), (2*(W.a₁)*(W.a₃) + (W.a₄)), ((W.a₁)*(W.a₂)*(W.a₃) + 6*(W.a₃)^2 + 6*(W.a₆)), (2*(W.a₁)^2*(W.a₃)^2 + 2*(W.a₁)^2*(W.a₆) + 2*(W.a₁)*(W.a₃)*(W.a₄) + 7*(W.a₂)*(W.a₃)^2 + 4*(W.a₂)*(W.a₆))],
    ![(0), (-(W.a₁)), (-3*(W.a₃)), ((W.a₁)^2 + 2*(W.a₂)), (5*(W.a₁)*(W.a₃) + 4*(W.a₄)), ((W.a₁)^3*(W.a₃) + (W.a₁)^2*(W.a₄) + 3*(W.a₁)*(W.a₂)*(W.a₃) + 2*(W.a₂)*(W.a₄) + 6*(W.a₃)^2 + 6*(W.a₆))],
    ![(0), (0), (-(W.a₁)), (3), ((W.a₁)^2 + 2*(W.a₂)), (5*(W.a₁)*(W.a₃) + 4*(W.a₄))]]

/-- Multiplication by `F_y`, reduced mod `H`, in the monomial basis. -/
def MyZ : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of ![![((W.a₃)), (0), (2*(W.a₁)*(W.a₆)), (6*(W.a₆)), (4*(W.a₂)*(W.a₆)), (3*(W.a₁)*(W.a₃)*(W.a₆) + 8*(W.a₄)*(W.a₆))],
    ![((W.a₁)), ((W.a₃)), ((W.a₁)*(W.a₄)), (4*(W.a₄)), (2*(W.a₂)*(W.a₄) + 6*(W.a₆)), (2*(W.a₁)*(W.a₃)*(W.a₄) + 4*(W.a₂)*(W.a₆) + 4*(W.a₄)^2)],
    ![(0), ((W.a₁)), ((W.a₃)), (2*(W.a₂)), (4*(W.a₄)), ((W.a₁)*(W.a₂)*(W.a₃) + 2*(W.a₂)*(W.a₄) + 6*(W.a₆))],
    ![(2), (0), (-(W.a₁)*(W.a₃)), (-3*(W.a₃)), (-2*(W.a₂)*(W.a₃)), (-2*(W.a₁)*(W.a₃)^2 - 2*(W.a₁)*(W.a₆) - 4*(W.a₃)*(W.a₄))],
    ![(0), (2), (0), (-(W.a₁)), (-3*(W.a₃)), (-(W.a₁)^2*(W.a₃) - (W.a₁)*(W.a₄) - 2*(W.a₂)*(W.a₃))],
    ![(0), (0), (2), (0), (-(W.a₁)), (-3*(W.a₃))]]

/-- The square presentation matrix of `O_Z`. -/
def PmZ : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of ![![((W.a₃)), (-(W.a₄)), (0), (-6*(W.a₆)), (-(W.a₁)*(W.a₆) + (W.a₃)*(W.a₄)), (-4*(W.a₂)*(W.a₆))],
    ![((W.a₁)), (-2*(W.a₂)), ((W.a₃)), (-4*(W.a₄)), ((W.a₂)*(W.a₃)), (-2*(W.a₂)*(W.a₄) - 6*(W.a₆))],
    ![(0), (-3), ((W.a₁)), (-2*(W.a₂)), ((W.a₃)), (-4*(W.a₄))],
    ![(2), ((W.a₁)), (0), (3*(W.a₃)), ((W.a₄)), (2*(W.a₂)*(W.a₃))],
    ![(0), (0), (2), ((W.a₁)), (0), (3*(W.a₃))],
    ![(0), (0), (0), (0), (-1), ((W.a₁))]]

/-- `M_x = P X_x`. -/
def XxZ : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of ![![(0), (0), (0), (2*(W.a₄)), ((W.a₂)*(W.a₄) + 3*(W.a₆)), (2*(W.a₁)*(W.a₃)*(W.a₄) + 2*(W.a₂)*(W.a₆) + 2*(W.a₄)^2)],
    ![(-1), (0), (0), (-(W.a₃)), (-(W.a₂)*(W.a₃)), (-(W.a₁)*(W.a₃)^2 + 2*(W.a₁)*(W.a₆) - 2*(W.a₃)*(W.a₄))],
    ![(0), (0), (0), ((W.a₂)), (2*(W.a₄)), ((W.a₁)*(W.a₂)*(W.a₃) + (W.a₂)*(W.a₄) + 3*(W.a₆))],
    ![(0), (-1), (0), ((W.a₁)), (2*(W.a₃)), ((W.a₁)^2*(W.a₃) + (W.a₁)*(W.a₄) + (W.a₂)*(W.a₃))],
    ![(0), (0), (0), (-3), (-2*(W.a₂)), (-3*(W.a₁)*(W.a₃) - 4*(W.a₄))],
    ![(0), (0), (-1), (0), ((W.a₁)), (2*(W.a₃))]]

/-- `M_y = P X_y`. -/
def XyZ : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of ![![(1), (0), ((W.a₄)), (0), (0), (-2*(W.a₃)*(W.a₄))],
    ![(0), (0), (-(W.a₃)), (0), (0), ((W.a₃)^2 - 2*(W.a₆))],
    ![(0), (1), (0), (0), (0), (-(W.a₂)*(W.a₃))],
    ![(0), (0), (0), (-1), (0), (-(W.a₁)*(W.a₃) - (W.a₄))],
    ![(0), (0), (-2), (0), (0), (3*(W.a₃))],
    ![(0), (0), (0), (0), (-1), (0)]]

/-- `P = M_x U_x + M_y U_y`. -/
def UxZ : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of ![![(0), (-1), (0), (0), (0), (0)],
    ![(0), (0), (0), (-1), (-(W.a₁)), (0)],
    ![(0), (0), (0), (0), (0), (-1)],
    ![(0), (0), (0), (0), (-1), (0)],
    ![(0), (0), (0), (0), (0), (0)],
    ![(0), (0), (0), (0), (0), (0)]]

/-- `P = M_x U_x + M_y U_y`. -/
def UyZ : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of ![![(1), (0), (0), (0), ((W.a₄)), (0)],
    ![(0), (0), (1), (0), ((W.a₂)), (0)],
    ![(0), (0), (0), (0), (1), (0)],
    ![(0), (0), (0), (0), (0), (0)],
    ![(0), (0), (0), (0), (0), (0)],
    ![(0), (0), (0), (0), (0), (0)]]

/-- Quotients by `H`. -/
def qxZ : Fin 6 → ZRing W :=
  ![(0),
    (3),
    (2*(cZ W W.a₂) + 3*(xZ W)),
    (-(cZ W W.a₁)),
    (-(cZ W W.a₁)*(cZ W W.a₂) - (cZ W W.a₁)*(xZ W) - 3*(cZ W W.a₃) + 3*(yZ W)),
    (-(cZ W W.a₁)^2*(cZ W W.a₃) + (cZ W W.a₁)^2*(yZ W) - (cZ W W.a₁)*(cZ W W.a₂)*(xZ W) - 2*(cZ W W.a₁)*(cZ W W.a₄) - (cZ W W.a₁)*(xZ W)^2 - 5*(cZ W W.a₂)*(cZ W W.a₃) + 2*(cZ W W.a₂)*(yZ W) - 3*(cZ W W.a₃)*(xZ W) + 3*(xZ W)*(yZ W))]

/-- Quotients by `H`. -/
def qyZ : Fin 6 → ZRing W :=
  ![(0),
    (0),
    ((cZ W W.a₁)),
    (2),
    (2*(cZ W W.a₂) + 2*(xZ W)),
    ((cZ W W.a₁)*(cZ W W.a₃) - (cZ W W.a₁)*(yZ W) + 2*(cZ W W.a₂)*(xZ W) + 4*(cZ W W.a₄) + 2*(xZ W)^2)]

lemma FxZ_monZ_0 : FxZ W * monZ W 0 = ∑ i, MxZ W i 0 • monZ W i + HZ W * qxZ W 0 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MxZ, qxZ, monZ, FxZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination (0) * hr

lemma FxZ_monZ_1 : FxZ W * monZ W 1 = ∑ i, MxZ W i 1 • monZ W i + HZ W * qxZ W 1 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MxZ, qxZ, monZ, FxZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination (0) * hr

lemma FxZ_monZ_2 : FxZ W * monZ W 2 = ∑ i, MxZ W i 2 • monZ W i + HZ W * qxZ W 2 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MxZ, qxZ, monZ, FxZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination (0) * hr

lemma FxZ_monZ_3 : FxZ W * monZ W 3 = ∑ i, MxZ W i 3 • monZ W i + HZ W * qxZ W 3 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MxZ, qxZ, monZ, FxZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination ((algebraMap k (OvRing W) W.a₁)) * hr

lemma FxZ_monZ_4 : FxZ W * monZ W 4 = ∑ i, MxZ W i 4 • monZ W i + HZ W * qxZ W 4 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MxZ, qxZ, monZ, FxZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination ((algebraMap k (OvRing W) W.a₁)*(AdjoinRoot.root (ovPoly W)) + 3*(algebraMap k (OvRing W) W.a₃)) * hr

lemma FxZ_monZ_5 : FxZ W * monZ W 5 = ∑ i, MxZ W i 5 • monZ W i + HZ W * qxZ W 5 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MxZ, qxZ, monZ, FxZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination ((algebraMap k (OvRing W) W.a₁)^2*(algebraMap k (OvRing W) W.a₃) + (algebraMap k (OvRing W) W.a₁)*(AdjoinRoot.root (ovPoly W))^2 + 2*(algebraMap k (OvRing W) W.a₂)*(algebraMap k (OvRing W) W.a₃) + 3*(algebraMap k (OvRing W) W.a₃)*(AdjoinRoot.root (ovPoly W))) * hr

lemma FyZ_monZ_0 : FyZ W * monZ W 0 = ∑ i, MyZ W i 0 • monZ W i + HZ W * qyZ W 0 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MyZ, qyZ, monZ, FyZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination (0) * hr

lemma FyZ_monZ_1 : FyZ W * monZ W 1 = ∑ i, MyZ W i 1 • monZ W i + HZ W * qyZ W 1 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MyZ, qyZ, monZ, FyZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination (0) * hr

lemma FyZ_monZ_2 : FyZ W * monZ W 2 = ∑ i, MyZ W i 2 • monZ W i + HZ W * qyZ W 2 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MyZ, qyZ, monZ, FyZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination (0) * hr

lemma FyZ_monZ_3 : FyZ W * monZ W 3 = ∑ i, MyZ W i 3 • monZ W i + HZ W * qyZ W 3 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MyZ, qyZ, monZ, FyZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination (-2) * hr

lemma FyZ_monZ_4 : FyZ W * monZ W 4 = ∑ i, MyZ W i 4 • monZ W i + HZ W * qyZ W 4 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MyZ, qyZ, monZ, FyZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination (-2*(AdjoinRoot.root (ovPoly W))) * hr

lemma FyZ_monZ_5 : FyZ W * monZ W 5 = ∑ i, MyZ W i 5 • monZ W i + HZ W * qyZ W 5 := by
  apply resZ_injective W
  have hr := ov_relation W
  simp only [Fin.sum_univ_six, MyZ, qyZ, monZ, FyZ, HZ, Matrix.of_apply]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_smul, resZ_xZ,
    resZ_yZ, resZ_cZ, Algebra.smul_def, map_zero]
  linear_combination (-(algebraMap k (OvRing W) W.a₁)*(algebraMap k (OvRing W) W.a₃) - 2*(AdjoinRoot.root (ovPoly W))^2) * hr

end ArithCoh.UniversalWeierstrass
