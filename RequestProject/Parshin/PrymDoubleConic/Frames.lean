import RequestProject.Parshin.Horikawa.Multiplication

/-!
Explicit transition matrices of the displayed finite canonical-ring frames.
The polynomial equation XZ=Y²+s*w gives the sixth transition column, rather
than assigning the desired determinant to a symbol. The residue identification
of these frames with geometric direct images is a separate standard input.
-/

set_option autoImplicit false
noncomputable section
open Matrix
open scoped BigOperators

namespace ArithCoh.Parshin.PrymDoubleConic

variable {R : Type*} [CommRing R]

/-- The common relative differential changes by -r. -/
def hodgeFrameTransition (r : R) : Matrix (Fin 3) (Fin 3) R :=
  (-r) • (1 : Matrix (Fin 3) (Fin 3) R)

/-- First five weighted generators scale by r²; w=r*(XZ-Y²)
gives the actual sixth column in the infinity ordinary-quadratic frame. -/
def quadraticFrameTransition (r : R) : Matrix (Fin 6) (Fin 6) R :=
  !![r^2,0,0,0,0,0;
     0,r^2,0,0,0,0;
     0,0,r^2,0,0,-r^3;
     0,0,0,r^2,0,0;
     0,0,0,0,r^2,0;
     0,0,0,0,0,r^3]

theorem hodgeFrameTransition_det (r : R) :
    (hodgeFrameTransition r).det = -r^3 := by
  unfold hodgeFrameTransition
  rw [Matrix.det_smul]
  simp
  ring

theorem quadraticFrameTransition_det (r : R) :
    (quadraticFrameTransition r).det = r^13 := by
  simp [quadraticFrameTransition, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Matrix.det_unique, Matrix.submatrix_apply,
    Fin.succAbove, Matrix.cons_val_two]
  ring

/-- This is the multiplication-frame diagram on s*r=1. Its infinity
matrix is the identity; all six ordinary quadratics scale by r². -/
theorem quadraticFrameTransition_multiplication (s r : R) (hsr : s*r = 1) :
    quadraticFrameTransition r * Horikawa.canonicalMultiplication s =
      (r^2) • (1 : Matrix (Fin 6) (Fin 6) R) := by
  have hcancel : r^3*s = r^2 := by
    calc
      r^3*s = (s*r)*r^2 := by ring
      _ = r^2 := by rw [hsr, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticFrameTransition, Horikawa.canonicalMultiplication,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two,
      Matrix.smul_apply, Matrix.one_apply, hcancel] <;> ring

theorem symmetricQuadraticTransition_det (r : R) :
    ((r^2) • (1 : Matrix (Fin 6) (Fin 6) R)).det = r^12 := by
  simp [Matrix.det_smul]
  ring

/-- The determinant-line transition is derived from both actual frame
determinants, with the fourth Hodge power retained. -/
theorem petriFrameTransition (r : R) :
    (quadraticFrameTransition r).det = r*(hodgeFrameTransition r).det^4 := by
  rw [quadraticFrameTransition_det, hodgeFrameTransition_det]
  ring

/-- The common Petri section with finite coordinate s has infinity
coordinate one. Thus the computed frame system adds no infinity zero. -/
theorem petriSectionInfinity (s r : R) (hsr : s*r = 1) :
    (Horikawa.canonicalMultiplication s).det * r = (1 : R) := by
  rw [Horikawa.canonical_multiplication_det]
  exact hsr

/-- Actual transverse Jacobian of (x-y²-s*w, w²-f) in (y,w),
with f_y represented by its value at the point. -/
def weightedResidueJacobian (s y w fy : R) : R :=
  (!![-2*y, -s; -fy, 2*w] : Matrix (Fin 2) (Fin 2) R).det

def finitePlaneGradient (s y q fy : R) : R := -4*y*q - s^2*fy

def infinityPlaneGradient (r y q fy : R) : R := fy + 4*r^2*y*q

theorem weightedResidueJacobian_elimination (s y w q fy : R) (hsw : s*w = q) :
    s * weightedResidueJacobian s y w fy = finitePlaneGradient s y q fy := by
  simp only [weightedResidueJacobian, Matrix.det_fin_two]
  dsimp [finitePlaneGradient]
  rw [← hsw]
  ring

theorem planeGradient_chart_change (s r y q fy : R) (hsr : s*r = 1) :
    s * infinityPlaneGradient r y q fy = -r * finitePlaneGradient s y q fy := by
  have h1 : s*r^2 = r := by
    calc
      s*r^2 = (s*r)*r := by ring
      _ = r := by rw [hsr, one_mul]
  have h2 : r*s^2 = s := by
    calc
      r*s^2 = (s*r)*s := by ring
      _ = s := by rw [hsr, one_mul]
  dsimp [infinityPlaneGradient, finitePlaneGradient]
  linear_combination 4*y*q*h1 - fy*h2

/-- Once residue adjunction identifies dx/J with the relative differential,
the common finite/infinity residue factor is exactly -r. This is derived
from the actual transverse Jacobian, rather than assigned as a transition. -/
theorem residue_frame_change {K : Type*} [Field K]
    (s r y w q fy : K) (hsr : s*r = 1) (hsw : s*w = q)
    (hJ : weightedResidueJacobian s y w fy ≠ 0) :
    (weightedResidueJacobian s y w fy)⁻¹ =
      -r * (infinityPlaneGradient r y q fy)⁻¹ := by
  have hr : r ≠ 0 := by intro hz; simp [hz] at hsr
  have hs : s ≠ 0 := by intro hz; simp [hz] at hsr
  have hElim := weightedResidueJacobian_elimination s y w q fy hsw
  have hChart := planeGradient_chart_change s r y q fy hsr
  have hRelation : infinityPlaneGradient r y q fy =
      -r * weightedResidueJacobian s y w fy := by
    apply mul_left_cancel₀ hs
    rw [hChart, ← hElim]
    ring
  rw [hRelation]
  field_simp [hr, hJ]

end ArithCoh.Parshin.PrymDoubleConic
