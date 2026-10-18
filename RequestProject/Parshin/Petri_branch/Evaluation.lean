import RequestProject.Parshin.Petri_branch.Plucker
import RequestProject.Parshin.PrymDoubleConic.FiniteChart
import Mathlib.LinearAlgebra.Vandermonde

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch
variable {R : Type*} [CommRing R]

/-- Subtracting the conjugate row gives a Vandermonde block and -2w_a.
The actual evaluation matrix is obtained by adding back row a. -/
def evaluationPacket {n : ℕ} (x w : Fin n→R) (a : Fin n) :
    Matrix (Fin n⊕Fin 1) (Fin n⊕Fin 1) R :=
  let B := Matrix.fromBlocks (Matrix.vandermonde x)
    (fun i (_ : Fin 1)=>w i) 0 (fun (_ _ : Fin 1)=>-2*w a)
  Matrix.updateRow B (Sum.inr 0) (B (Sum.inr 0)+(1:R) • B (Sum.inl a))

lemma evaluationPacket_rows {n : ℕ} (x w : Fin n→R) (a i j : Fin n) :
    evaluationPacket x w a (Sum.inl i) (Sum.inl j)=(x i)^j.val ∧
    evaluationPacket x w a (Sum.inl i) (Sum.inr 0)=w i ∧
    evaluationPacket x w a (Sum.inr 0) (Sum.inl j)=(x a)^j.val ∧
    evaluationPacket x w a (Sum.inr 0) (Sum.inr 0)=-w a := by
  simp [evaluationPacket,Matrix.updateRow,Matrix.vandermonde]
  ring

theorem evaluationPacket_det {n : ℕ} (x w : Fin n→R) (a : Fin n) :
    (evaluationPacket x w a).det=-2*w a*(Matrix.vandermonde x).det := by
  unfold evaluationPacket
  rw [Matrix.det_updateRow_add_smul_self _ (by simp),Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fin_one]
  ring

def evaluationSix (x w : Fin 5→R) : Matrix (Fin 6) (Fin 6) R :=
  (evaluationPacket x w 0).submatrix (finSumFinEquiv (m:=5) (n:=1)).symm (finSumFinEquiv (m:=5) (n:=1)).symm

theorem evaluationSix_det (x w : Fin 5→R) :
    (evaluationSix x w).det=-2*w 0*(Matrix.vandermonde x).det := by
  rw [evaluationSix,Matrix.det_submatrix_equiv_self,evaluationPacket_det]

lemma vandermonde_five_integer :
    (Matrix.vandermonde (![0,1,2,3,4]:Fin 5→R)).det=288 := by
  have hu : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide
  have h0 : Finset.Ioi (0:Fin 5)={1,2,3,4} := by decide
  have h1 : Finset.Ioi (1:Fin 5)={2,3,4} := by decide
  have h2 : Finset.Ioi (2:Fin 5)={3,4} := by decide
  have h3 : Finset.Ioi (3:Fin 5)={4} := by decide
  have h4 : Finset.Ioi (4:Fin 5)=∅ := by decide
  rw [Matrix.det_vandermonde,hu]
  simp only [Finset.prod_insert (by decide : (0:Fin 5) ∉ ({1,2,3,4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (1:Fin 5) ∉ ({2,3,4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (2:Fin 5) ∉ ({3,4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (3:Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.prod_singleton, h0,h1,h2,h3,h4,Finset.prod_empty]
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]

lemma vandermonde_adapted (c : R) (hc : c^2=2) :
    (Matrix.vandermonde (![0,1,-1,c,2*c]:Fin 5→R)).det=56*c := by
  have hu : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide
  have h0 : Finset.Ioi (0:Fin 5)={1,2,3,4} := by decide
  have h1 : Finset.Ioi (1:Fin 5)={2,3,4} := by decide
  have h2 : Finset.Ioi (2:Fin 5)={3,4} := by decide
  have h3 : Finset.Ioi (3:Fin 5)={4} := by decide
  have h4 : Finset.Ioi (4:Fin 5)=∅ := by decide
  rw [Matrix.det_vandermonde,hu]
  simp only [Finset.prod_insert (by decide : (0:Fin 5) ∉ ({1,2,3,4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (1:Fin 5) ∉ ({2,3,4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (2:Fin 5) ∉ ({3,4} : Finset (Fin 5))),
    Finset.prod_insert (by decide : (3:Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.prod_singleton, h0,h1,h2,h3,h4,Finset.prod_empty]
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  linear_combination (16*c^5+12*c^3+28*c)*hc

theorem adapted_packet_det (w : Fin 5→R) (c : R) (hc : c^2=2) :
    (evaluationSix ![0,1,-1,c,2*c] w).det=-112*c*w 0 := by
  rw [evaluationSix_det,vandermonde_adapted c hc]
  ring

theorem integer_packet_det (w : Fin 5→R) :
    (evaluationSix ![0,1,2,3,4] w).det=-576*w 0 := by
  rw [evaluationSix_det,vandermonde_five_integer]
  ring

/-- Composite uses the pre-existing Petri matrix derived from the actual
quadratic quotient presentation, not an assumed target determinant. -/
theorem integer_packet_composite_det (w : Fin 5→R) (s : R) :
    (evaluationSix ![0,1,2,3,4] w*PrymDoubleConic.petriMatrix s).det=-576*w 0*s := by
  rw [Matrix.det_mul,integer_packet_det,PrymDoubleConic.petriMatrix_det]

theorem canonical_three_det : ( !![1,0,0;1,1,1;1,-1,1] : Matrix (Fin 3) (Fin 3) R).det=2 := by
  norm_num [Matrix.det_fin_three,Matrix.cons_val_two]

end ArithCoh.Parshin.Petri_branch
