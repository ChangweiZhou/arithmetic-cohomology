import RequestProject.Parshin.IterationTwentyFour.CotreePacket
import RequestProject.Parshin.IterationTwentyFour.ProjectionEnergy
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Five explicit integral cycle matrices and cotree monomial packets. All
identities hold for arbitrary real lengths, not just the numerical samples.
The enumeration up to graph isomorphism and geometric specialization are not
claimed by these explicit-model theorems. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Matrix
namespace ArithCoh.Parshin.IterationTwentyFour

def cycleGram (B : Matrix (Fin 3) (Fin 6) ℝ) (l : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  B * Matrix.diagonal l * Bᵀ

def cycles1 : Matrix (Fin 3) (Fin 6) ℝ := ![![-1, 1, 0, 0, 0, 0], ![-1, 0, 1, -1, 1, 0], ![-1, 0, 1, -1, 0, 1]]
def cotrees1 : Finset (Finset (Fin 6)) := {{1, 4, 5}, {1, 3, 5}, {1, 3, 4}, {1, 2, 5}, {1, 2, 4}, {0, 4, 5}, {0, 3, 5}, {0, 3, 4}, {0, 2, 5}, {0, 2, 4}, {0, 1, 5}, {0, 1, 4}}

theorem cotrees1_nonempty : cotrees1.Nonempty := by
  exact ⟨{1, 4, 5}, by decide⟩

theorem cotrees1_rank (S : Finset (Fin 6)) (hS : S ∈ cotrees1) : S.card=3 := by
  simp only [cotrees1, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cycleGram1_det (l : Fin 6 → ℝ) :
    (cycleGram cycles1 l).det = packet cotrees1 l := by
  simp (disch := decide) [Finset.sum_insert, Finset.prod_insert, cycleGram, cycles1, cotrees1, packet, Matrix.det_fin_three,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  ring

theorem cycleGram1_positive {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    0 < (cycleGram cycles1 l).det := by
  rw [cycleGram1_det]
  exact packet_positive cotrees1_nonempty hl

def cycles2 : Matrix (Fin 3) (Fin 6) ℝ := ![![1, 0, 0, 0, 0, 0], ![0, 0, -1, 1, 0, 0], ![0, 0, 0, 0, 0, 1]]
def cotrees2 : Finset (Finset (Fin 6)) := {{0, 3, 5}, {0, 2, 5}}

theorem cotrees2_nonempty : cotrees2.Nonempty := by
  exact ⟨{0, 3, 5}, by decide⟩

theorem cotrees2_rank (S : Finset (Fin 6)) (hS : S ∈ cotrees2) : S.card=3 := by
  simp only [cotrees2, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl <;> decide

theorem cycleGram2_det (l : Fin 6 → ℝ) :
    (cycleGram cycles2 l).det = packet cotrees2 l := by
  simp (disch := decide) [Finset.sum_insert, Finset.prod_insert, cycleGram, cycles2, cotrees2, packet, Matrix.det_fin_three,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  ring

theorem cycleGram2_positive {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    0 < (cycleGram cycles2 l).det := by
  rw [cycleGram2_det]
  exact packet_positive cotrees2_nonempty hl

def cycles3 : Matrix (Fin 3) (Fin 6) ℝ := ![![1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 1, 0], ![0, 0, 1, -1, 0, 1]]
def cotrees3 : Finset (Finset (Fin 6)) := {{0, 4, 5}, {0, 3, 5}, {0, 3, 4}, {0, 2, 5}, {0, 2, 4}}

theorem cotrees3_nonempty : cotrees3.Nonempty := by
  exact ⟨{0, 4, 5}, by decide⟩

theorem cotrees3_rank (S : Finset (Fin 6)) (hS : S ∈ cotrees3) : S.card=3 := by
  simp only [cotrees3, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl <;> decide

theorem cycleGram3_det (l : Fin 6 → ℝ) :
    (cycleGram cycles3 l).det = packet cotrees3 l := by
  simp (disch := decide) [Finset.sum_insert, Finset.prod_insert, cycleGram, cycles3, cotrees3, packet, Matrix.det_fin_three,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  ring

theorem cycleGram3_positive {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    0 < (cycleGram cycles3 l).det := by
  rw [cycleGram3_det]
  exact packet_positive cotrees3_nonempty hl

def cycles4 : Matrix (Fin 3) (Fin 6) ℝ := ![![1, -1, 0, 1, 0, 0], ![1, 0, -1, 0, 1, 0], ![0, 1, -1, 0, 0, 1]]
def cotrees4 : Finset (Finset (Fin 6)) := {{3, 4, 5}, {2, 3, 5}, {2, 3, 4}, {1, 4, 5}, {1, 3, 4}, {1, 2, 5}, {1, 2, 4}, {1, 2, 3}, {0, 4, 5}, {0, 3, 5}, {0, 2, 5}, {0, 2, 4}, {0, 2, 3}, {0, 1, 5}, {0, 1, 4}, {0, 1, 3}}

theorem cotrees4_nonempty : cotrees4.Nonempty := by
  exact ⟨{3, 4, 5}, by decide⟩

theorem cotrees4_rank (S : Finset (Fin 6)) (hS : S ∈ cotrees4) : S.card=3 := by
  simp only [cotrees4, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cycleGram4_det (l : Fin 6 → ℝ) :
    (cycleGram cycles4 l).det = packet cotrees4 l := by
  simp (disch := decide) [Finset.sum_insert, Finset.prod_insert, cycleGram, cycles4, cotrees4, packet, Matrix.det_fin_three,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  ring

theorem cycleGram4_positive {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    0 < (cycleGram cycles4 l).det := by
  rw [cycleGram4_det]
  exact packet_positive cotrees4_nonempty hl

def cycles5 : Matrix (Fin 3) (Fin 6) ℝ := ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
def cotrees5 : Finset (Finset (Fin 6)) := {{0, 4, 5}}

theorem cotrees5_nonempty : cotrees5.Nonempty := by
  exact ⟨{0, 4, 5}, by decide⟩

theorem cotrees5_rank (S : Finset (Fin 6)) (hS : S ∈ cotrees5) : S.card=3 := by
  simp only [cotrees5, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl <;> decide

theorem cycleGram5_det (l : Fin 6 → ℝ) :
    (cycleGram cycles5 l).det = packet cotrees5 l := by
  simp (disch := decide) [Finset.sum_insert, Finset.prod_insert, cycleGram, cycles5, cotrees5, packet, Matrix.det_fin_three,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  ring

theorem cycleGram5_positive {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    0 < (cycleGram cycles5 l).det := by
  rw [cycleGram5_det]
  exact packet_positive cotrees5_nonempty hl

end ArithCoh.Parshin.IterationTwentyFour
