module
public import RequestProject.Parshin.Ramification.Invariants
public import Mathlib.Analysis.Matrix.PosDef

/-! # The four-line residue regression
Actual residue coefficients, conservation, every three-row minor, and the
anisotropic positive Gram polynomial are checked over a commutative ring.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix
namespace ArithCoh.Parshin.Ramification
section Ring
variable {R : Type*} [CommRing R]
def cycleMatrix : Matrix (Fin 6) (Fin 3) R := fun i j =>
  match i.val,j.val with
  | 0,0 | 0,1 | 1,2 | 3,0 | 4,1 | 5,2 => 1
  | 1,0 | 2,1 | 2,2 => -1
  | _,_ => 0
def incidenceMatrix : Matrix (Fin 4) (Fin 6) R :=
  !![1,1,1,0,0,0; -1,0,0,1,1,0; 0,-1,0,-1,0,1; 0,0,-1,0,-1,-1]
def residueVector (p q r : R) : Fin 6 → R := ![-r,q,r-q,-p,p-r,q-p]
def residueFrame : Matrix (Fin 3) (Fin 3) R := !![-1,0,0; -1,0,1; -1,-1,0]
def psi (l : Fin 6 → R) :=
  l 0*l 1*l 3 +
  l 0*l 1*l 4 +
  l 0*l 1*l 5 +
  l 0*l 2*l 3 +
  l 0*l 2*l 4 +
  l 0*l 2*l 5 +
  l 0*l 3*l 5 +
  l 0*l 4*l 5 +
  l 1*l 2*l 3 +
  l 1*l 2*l 4 +
  l 1*l 2*l 5 +
  l 1*l 3*l 4 +
  l 1*l 4*l 5 +
  l 2*l 3*l 4 +
  l 2*l 3*l 5 +
  l 3*l 4*l 5

theorem residue_conservation : (incidenceMatrix : Matrix (Fin 4) (Fin 6) R) * (cycleMatrix : Matrix (Fin 6) (Fin 3) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [incidenceMatrix,cycleMatrix,Matrix.mul_apply,Fin.sum_univ_succ]

theorem residue_frame_columns :
    (fun (i : Fin 6) (j : Fin 3) => residueVector ((residueFrame : Matrix (Fin 3) (Fin 3) R) 0 j) (residueFrame (R := R) 1 j) (residueFrame (R := R) 2 j) i) =
      (cycleMatrix : Matrix (Fin 6) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [residueFrame,residueVector,cycleMatrix]

theorem residue_frame_det : (residueFrame : Matrix (Fin 3) (Fin 3) R).det = -1 := by
  simp [residueFrame,Matrix.det_fin_three]

theorem K4_gram_polynomial (l : Fin 6 → R) :
    ((cycleMatrix : Matrix (Fin 6) (Fin 3) R).transpose*Matrix.diagonal l*cycleMatrix).det = psi l := by
  simp [cycleMatrix,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,
    Matrix.det_fin_three,Fin.sum_univ_succ,psi]
  ring

theorem K4_equal_width (l : R) : psi (fun _ => l) = 16*l^3 := by unfold psi; ring

def threeRowMinor (i j k : Fin 6) : Matrix (Fin 3) (Fin 3) R :=
  fun r c => cycleMatrix (![i,j,k] r) c

def forbiddenTriple (i j k : Fin 6) : Prop :=
  (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=3 ∧ k=4) ∨
  (i=1 ∧ j=3 ∧ k=5) ∨ (i=2 ∧ j=4 ∧ k=5)

instance (i j k : Fin 6) : Decidable (forbiddenTriple i j k) := by
  unfold forbiddenTriple
  infer_instance

theorem K4_minors (i j k : Fin 6) (hij : i<j) (hjk : j<k) :
    (threeRowMinor i j k : Matrix (Fin 3) (Fin 3) R).det^2 =
      if forbiddenTriple i j k then 0 else 1 := by
  classical
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [threeRowMinor,cycleMatrix,Matrix.det_fin_three,forbiddenTriple,Matrix.cons_val_two] at * <;> simp_all [Fin.ext_iff]

end Ring

theorem psi_positive (l : Fin 6 → ℝ) (hl : ∀ i, 0 < l i) : 0 < psi l := by
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  have h3 := hl 3
  have h4 := hl 4
  have h5 := hl 5
  unfold psi
  positivity

/-- A genuine change of residue frame retains its determinant factor. -/
theorem K4_frame_factor (l : Fin 6 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (((cycleMatrix : Matrix (Fin 6) (Fin 3) ℂ)*A)ᴴ*Matrix.diagonal l*(cycleMatrix*A)).det =
      (conj A.det*A.det)*psi l := by
  have hB : (cycleMatrix : Matrix (Fin 6) (Fin 3) ℂ)ᴴ = cycleMatrix.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cycleMatrix,Matrix.conjTranspose_apply]
  rw [Matrix.conjTranspose_mul,hB]
  have heq : Aᴴ*(cycleMatrix : Matrix (Fin 6) (Fin 3) ℂ).transpose*Matrix.diagonal l*
      ((cycleMatrix : Matrix (Fin 6) (Fin 3) ℂ)*A) =
      Aᴴ*((cycleMatrix : Matrix (Fin 6) (Fin 3) ℂ).transpose*Matrix.diagonal l*cycleMatrix)*A := by
    simp only [Matrix.mul_assoc]
  rw [heq,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,K4_gram_polynomial]
  change conj A.det*psi l*A.det = _
  ring

/-- Nonzero perturbation at each of the six intersections. Identifying
these charts as nodal smoothings is the standard geometric input. -/
theorem four_line_perturbation_values :
    (0:ℚ)^4+0^4+1^4 = 1 ∧ 0^4+1^4+0^4 = (1:ℚ) ∧
    0^4+1^4+(-1)^4 = (2:ℚ) ∧ 1^4+0^4+0^4 = (1:ℚ) ∧
    1^4+0^4+(-1)^4 = (2:ℚ) ∧ 1^4+(-1)^4+0^4 = (2:ℚ) := by norm_num
end ArithCoh.Parshin.Ramification
