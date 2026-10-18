import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLC
variable {R : Type*} [CommRing R]

/-- Rows express (s omega_1, omega_2-r omega_1, omega_3) in the
naive frame. This is an actual matrix, not a Hodge-lattice input structure. -/
def stableFrameMatrix (s r : R) : Matrix (Fin 3) (Fin 3) R :=
  !![s,0,0; -r,1,0; 0,0,1]

theorem stableFrameMatrix_det (s r : R) : (stableFrameMatrix s r).det=s := by
  simp [stableFrameMatrix,Matrix.det_fin_three]

/-- The actual image of the frame matrix has just one divisibility constraint.
This module calculation does not identify the image with geometric sections. -/
theorem stableFrame_image (s r : R) (w : Fin 3→R) :
    (∃v : Fin 3→R, (stableFrameMatrix s r).mulVec v=w) ↔
      ∃a : R, w 0=s*a := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v 0,?_⟩
    have h0 := congrArg (fun f : Fin 3→R=>f 0) hv
    simpa [stableFrameMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using h0.symm
  · rintro ⟨a,ha⟩
    refine ⟨![a,w 1+r*a,w 2],?_⟩
    ext i
    fin_cases i <;> simp [stableFrameMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,ha] <;> ring

/-- The scalar-section frame comparison, including all powers, is algebraic.
Calling either frame a geometric Hodge basis still requires its construction. -/
theorem frame_scalar_comparison (s r delta frame : R) :
    delta^2*((stableFrameMatrix s r).det*frame)^9=
      s^9*(delta^2*frame^9) := by
  rw [stableFrameMatrix_det];ring

end ArithCoh.Parshin.PicardXLC
