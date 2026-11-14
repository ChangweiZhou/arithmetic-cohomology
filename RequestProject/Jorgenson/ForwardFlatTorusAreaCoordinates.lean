module

public import RequestProject.Jorgenson.ForwardFlatTorusMetricCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Actual Euclidean area change under the complex period coordinate map. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def flatPeriodCoordinatePi (a b : ℝ) (x : Fin 2 → ℝ) : ℂ :=
  flatPeriodCoordinate a b (x 0, x 1)

def flatPeriodRealMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, a; 0, b]

theorem flatPeriodRealMatrix_det (a b : ℝ) :
    (flatPeriodRealMatrix a b).det = b := by
  simp [flatPeriodRealMatrix, Matrix.det_fin_two]

theorem flatPeriodCoordinatePi_eq (a b : ℝ) :
    flatPeriodCoordinatePi a b =
      Complex.measurableEquivPi.symm ∘ Matrix.toLin' (flatPeriodRealMatrix a b) := by
  funext x
  apply Complex.ext <;>
    simp [flatPeriodCoordinatePi, flatPeriodCoordinate, flatPeriodRealMatrix,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im]

/-- The genuine period map pushes forward Euclidean area with its Jacobian. -/
theorem flatPeriodCoordinatePi_map_volume (a b : ℝ) (hb : b ≠ 0) :
    Measure.map (flatPeriodCoordinatePi a b) volume =
      ENNReal.ofReal |b⁻¹| • (volume : Measure ℂ) := by
  have hd : (flatPeriodRealMatrix a b).det ≠ 0 := by
    rwa [flatPeriodRealMatrix_det]
  rw [flatPeriodCoordinatePi_eq, ← Measure.map_map
    Complex.measurableEquivPi.symm.measurable
    (Matrix.toLin' (flatPeriodRealMatrix a b)).continuous_on_pi.measurable]
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd, Measure.map_smul,
    Complex.volume_preserving_equiv_pi.symm.map_eq, flatPeriodRealMatrix_det]

end ArithCoh.Jorgenson.ForwardFlatTorus
