module
public import RequestProject.Parshin.PrymOneNodeMetric.Products
public import RequestProject.Parshin.PrymOneNodeMetric.Limits
set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymOneNodeMetric
variable {R : Type*} [CommRing R]

/-- The normalized limit keeps each bounded column and retains just the
node coefficient of the toric-square column. -/
def pureNodeColumn (M : Matrix (Fin 6) (Fin 6) R) (k : Fin 6) :
    Matrix (Fin 6) (Fin 6) R := fun i j => if j = k ∧ i ≠ 0 then 0 else M i j

/-- Discarding the toric square's bounded-component coordinates preserves
the determinant when it is the sole nonzero column in the node row. -/
theorem pureNodeColumn_det (M : Matrix (Fin 6) (Fin 6) R) (k : Fin 6)
    (hrow : ∀ j, j ≠ k → M 0 j = 0) :
    (pureNodeColumn M k).det = M.det := by
  rw [Matrix.det_succ_row_zero,Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he : j = k
  · subst j
    have hsub : (pureNodeColumn M k).submatrix Fin.succ (Fin.succAbove k) =
        M.submatrix Fin.succ (Fin.succAbove k) := by
      ext i j
      simp [pureNodeColumn,Matrix.submatrix_apply,Fin.succAbove_ne]
    simp [pureNodeColumn,hsub]
  · simp [pureNodeColumn,hrow j he,he]

theorem pureNodeColumn_mixed_det (a b₆ b₇ b₈ : R) :
    (pureNodeColumn (mixedProductMatrix a 0 b₆ b₇ b₈) 4).det =
      a*(0-b₆)*(0-b₇)*(0-b₈)*(a-b₆)*(a-b₇)*(a-b₈) := by
  rw [pureNodeColumn_det _ _ (mixed_bounded_node_row a b₆ b₇ b₈),mixedProductMatrix_det]
  simp

theorem pureNodeColumn_mixed_unit (a b₆ b₇ b₈ : R)
    (ha : IsUnit a) (h₆ : IsUnit b₆) (h₇ : IsUnit b₇) (h₈ : IsUnit b₈)
    (ha₆ : IsUnit (a-b₆)) (ha₇ : IsUnit (a-b₇)) (ha₈ : IsUnit (a-b₈)) :
    IsUnit (pureNodeColumn (mixedProductMatrix a 0 b₆ b₇ b₈) 4) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [pureNodeColumn_det _ _ (mixed_bounded_node_row a b₆ b₇ b₈)]
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (mixedProductMatrix_central_unit a b₆ b₇ b₈ ha h₆ h₇ h₈ ha₆ ha₇ ha₈)

/-- The actual six selected limiting columns prove limiting full row rank.
The rest of the packet can be arbitrarily redundant. -/
theorem leading_packet_injective {m : ℕ} (Z : Matrix (Fin 6) (Fin m) ℂ)
    (s : Fin 6 → Fin m) (a b₆ b₇ b₈ : ℂ)
    (ha : a ≠ 0) (h₆ : b₆ ≠ 0) (h₇ : b₇ ≠ 0) (h₈ : b₈ ≠ 0)
    (ha₆ : a ≠ b₆) (ha₇ : a ≠ b₇) (ha₈ : a ≠ b₈)
    (hcolumns : Z.submatrix id s = pureNodeColumn (mixedProductMatrix a 0 b₆ b₇ b₈) 4) :
    Function.Injective Z.vecMul := by
  apply vecMul_injective_of_selected_minor Z s
  rw [hcolumns]
  exact pureNodeColumn_mixed_unit a b₆ b₇ b₈
    (isUnit_iff_ne_zero.mpr ha) (isUnit_iff_ne_zero.mpr h₆)
    (isUnit_iff_ne_zero.mpr h₇) (isUnit_iff_ne_zero.mpr h₈)
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha₆))
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha₇))
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha₈))

end ArithCoh.Parshin.PrymOneNodeMetric
