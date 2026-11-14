module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
This spells out the Euclidean normalization
of the already defined physical parameter-cell pushforward measure. It does not
change that measure, the original cover periods, or the Laplacian scale.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def originalCoverPhysicalPeriodRealMatrix
    (c : SpinDoubleCoverKind) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![originalCoverPhysicalLength c,
      originalCoverPhysicalLength c * ForwardElliptic.originalCoverReducedA c a;
      0, originalCoverPhysicalLength c * ForwardElliptic.originalCoverReducedB c b]

theorem originalCoverPhysicalPeriodRealMatrix_det
    (c : SpinDoubleCoverKind) (a b : ℝ) :
    (originalCoverPhysicalPeriodRealMatrix c a b).det = 2 * b := by
  calc
    _ = (originalCoverPhysicalLength c)^2 *
        ForwardElliptic.originalCoverReducedB c b := by
      simp [originalCoverPhysicalPeriodRealMatrix, Matrix.det_fin_two,
        pow_two, mul_assoc]
    _ = 2 * b := originalCoverPhysicalJacobian_eq_area c b

theorem originalCoverPhysicalPeriodCoordinatePi_matrix
    (c : SpinDoubleCoverKind) (a b : ℝ) :
    originalCoverPhysicalPeriodCoordinatePi c a b =
      Complex.measurableEquivPi.symm ∘
        Matrix.toLin' (originalCoverPhysicalPeriodRealMatrix c a b) := by
  funext x
  apply Complex.ext <;>
    simp [originalCoverPhysicalPeriodCoordinatePi, flatPeriodCoordinatePi,
      flatPeriodCoordinate, originalCoverPhysicalPeriodRealMatrix,
      Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem originalCoverPhysicalPeriodCoordinatePi_map_volume
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measure.map (originalCoverPhysicalPeriodCoordinatePi c a b) volume =
      ENNReal.ofReal |(2*b)⁻¹| • (volume : Measure ℂ) := by
  have hd : (originalCoverPhysicalPeriodRealMatrix c a b).det ≠ 0 := by
    rw [originalCoverPhysicalPeriodRealMatrix_det]
    exact mul_ne_zero (by norm_num) hb.ne'
  rw [originalCoverPhysicalPeriodCoordinatePi_matrix, ← Measure.map_map
    Complex.measurableEquivPi.symm.measurable
    (Matrix.toLin' (originalCoverPhysicalPeriodRealMatrix c a b)).continuous_on_pi.measurable]
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd, Measure.map_smul,
    Complex.volume_preserving_equiv_pi.symm.map_eq,
    originalCoverPhysicalPeriodRealMatrix_det]

def originalCoverPhysicalPeriodCoordinatePiHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (Fin 2 → ℝ) ≃ₜ ℂ :=
  (flatPeriodCoordinatePiHomeomorph
    (ForwardElliptic.originalCoverReducedA c a)
    (ForwardElliptic.originalCoverReducedB c b)
    (ForwardElliptic.originalCoverReducedB_pos c b hb).ne').trans
      (Homeomorph.mulLeft₀ (originalCoverPhysicalLength c : ℂ)
        (Complex.ofReal_ne_zero.mpr (originalCoverPhysicalLength_pos c).ne'))

/-- The original physical pushforward measure is normalized Euclidean
area on the actual physical cell, with its derived factor 1/(2*b). -/
theorem originalCoverPhysicalNormalizedPeriodMeasure_eq_euclidean
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalNormalizedPeriodMeasure c a b =
      ENNReal.ofReal |(2*b)⁻¹| •
        (volume : Measure ℂ).restrict
          (originalCoverPhysicalPeriodCoordinatePi c a b '' flatUnitCell) := by
  let e := originalCoverPhysicalPeriodCoordinatePiHomeomorph c a b hb
  have h := congrArg (fun μ : Measure ℂ => μ.restrict (e '' flatUnitCell))
    (originalCoverPhysicalPeriodCoordinatePi_map_volume c a b hb)
  change (Measure.map e volume).restrict (e '' flatUnitCell) =
    (ENNReal.ofReal |(2*b)⁻¹| • (volume : Measure ℂ)).restrict
      (e '' flatUnitCell) at h
  have hr : (Measure.map e (volume : Measure (Fin 2 → ℝ))).restrict
      (e '' flatUnitCell) =
      Measure.map e (volume.restrict (e ⁻¹' (e '' flatUnitCell))) := by
    simpa only [Homeomorph.toMeasurableEquiv_coe] using
      (e.toMeasurableEquiv.restrict_map (volume : Measure (Fin 2 → ℝ))
        (e '' flatUnitCell))
  rw [hr, Set.preimage_image_eq _ e.injective, Measure.restrict_smul] at h
  exact h

end ArithCoh.Jorgenson.ForwardFlatTorus
