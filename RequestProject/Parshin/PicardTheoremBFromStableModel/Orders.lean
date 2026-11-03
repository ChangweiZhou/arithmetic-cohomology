import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! Distinct local orders via an actual triangular jet matrix. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTheoremBFromStableModel
open PowerSeries
variable {k : Type*} [Field k]

def jetMap (n : ℕ) : k⟦X⟧ →ₗ[k] (Fin n → k) :=
  LinearMap.pi (fun i => coeff i.val)
def orderedSeries {n : ℕ} (u : Fin n → k⟦X⟧) (i : Fin n) : k⟦X⟧ := X^i.val*u i
def jetMatrix {n : ℕ} (u : Fin n → k⟦X⟧) : Matrix (Fin n) (Fin n) k :=
  fun i j => coeff i.val (orderedSeries u j)

lemma jet_matrix_lower {n : ℕ} (u : Fin n → k⟦X⟧) :
    (jetMatrix u).BlockTriangular OrderDual.toDual := by
  intro i j hij
  have h : ¬(j.val ≤ i.val) := Nat.not_le.mpr hij
  simp [jetMatrix,orderedSeries,coeff_X_pow_mul',h]

lemma jet_matrix_det {n : ℕ} (u : Fin n → k⟦X⟧) :
    (jetMatrix u).det=∏ i,coeff 0 (u i) := by
  rw [Matrix.det_of_lowerTriangular _ (jet_matrix_lower u)]
  apply Finset.prod_congr rfl
  intro i hi
  simp [jetMatrix,orderedSeries,coeff_X_pow_mul']

/-- No constant-unit approximation: the unit series may have arbitrary
higher coefficients. Their different orders force linear independence. -/
theorem distinct_orders_independent {n : ℕ} (u : Fin n → k⟦X⟧)
    (hu : ∀ i,coeff 0 (u i)≠0) : LinearIndependent k (orderedSeries u) := by
  have hdet : (jetMatrix u).det≠0 := by
    rw [jet_matrix_det]
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => hu i)
  apply LinearIndependent.of_comp (jetMap n)
  exact Matrix.linearIndependent_cols_of_det_ne_zero hdet

/-- The shifted bicanonical main-component orders are 0,1,2,3,4
(the original Laurent orders are -2,-1,0,1,2). -/
theorem five_main_orders_independent (u : Fin 5 → k⟦X⟧)
    (hu : ∀ i,coeff 0 (u i)≠0) : LinearIndependent k (orderedSeries u) :=
  distinct_orders_independent u hu

theorem two_hodge_orders_independent (u : Fin 2 → k⟦X⟧)
    (hu : ∀ i,coeff 0 (u i)≠0) : LinearIndependent k (orderedSeries u) :=
  distinct_orders_independent u hu
end ArithCoh.Parshin.PicardTheoremBFromStableModel
