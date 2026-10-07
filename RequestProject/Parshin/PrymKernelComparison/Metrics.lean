import RequestProject.Parshin.PrymKernelComparison.ExactSequence
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymKernelComparison

def graphGram {r s : ℕ} (HP : Matrix (Fin r) (Fin r) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ) (T : Matrix (Fin r) (Fin s) ℂ) :=
  HW + T.conjTranspose * HP * T

def detectorCometric {r : ℕ} (B HP : Matrix (Fin r) (Fin r) ℂ) :=
  B * HP⁻¹ * B.conjTranspose

def packetCometric {r s : ℕ} (B HP : Matrix (Fin r) (Fin r) ℂ)
    (C : Matrix (Fin r) (Fin s) ℂ) (HW : Matrix (Fin s) (Fin s) ℂ) :=
  detectorCometric B HP + C * HW⁻¹ * C.conjTranspose

/-- Pullback of the prescribed orthogonal source Gram along the actual graph
inclusion. The kernel metric is derived from the source, not replaced. -/
theorem graphGram_pullback {r s : ℕ} (HP : Matrix (Fin r) (Fin r) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ) (T : Matrix (Fin r) (Fin s) ℂ) :
    (Matrix.fromRows (-T) 1).conjTranspose * Matrix.fromBlocks HP 0 0 HW *
      Matrix.fromRows (-T) 1 = graphGram HP HW T := by
  simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows,graphGram,add_comm]

theorem graphGram_posDef {r s : ℕ} (HP : Matrix (Fin r) (Fin r) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ) (T : Matrix (Fin r) (Fin s) ℂ)
    (hP : HP.PosDef) (hW : HW.PosDef) : (graphGram HP HW T).PosDef :=
  hW.add_posSemidef (hP.posSemidef.conjTranspose_mul_mul_same T)

theorem detectorCometric_posDef {r : ℕ} (B HP : Matrix (Fin r) (Fin r) ℂ)
    (hB : IsUnit B) (hP : HP.PosDef) : (detectorCometric B HP).PosDef := by
  simpa only [detectorCometric,Matrix.star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hB).mpr hP.inv

theorem packetCometric_posDef {r s : ℕ} (B HP : Matrix (Fin r) (Fin r) ℂ)
    (C : Matrix (Fin r) (Fin s) ℂ) (HW : Matrix (Fin s) (Fin s) ℂ)
    (hB : IsUnit B) (hP : HP.PosDef) (hW : HW.PosDef) :
    (packetCometric B HP C HW).PosDef :=
  (detectorCometric_posDef B HP hB hP).add_posSemidef
    (hW.inv.posSemidef.mul_mul_conjTranspose_same C)

theorem detector_graph_factor {r s : ℕ} (B : Matrix (Fin r) (Fin r) ℂ)
    (C : Matrix (Fin r) (Fin s) ℂ) (hB : IsUnit B) : B * (B⁻¹*C) = C := by
  rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB),
    Matrix.one_mul]

theorem packetCometric_factor {r s : ℕ} (B HP : Matrix (Fin r) (Fin r) ℂ)
    (C : Matrix (Fin r) (Fin s) ℂ) (HW : Matrix (Fin s) (Fin s) ℂ)
    (hB : IsUnit B) :
    packetCometric B HP C HW =
      B * (HP⁻¹ + (B⁻¹*C)*HW⁻¹*(B⁻¹*C).conjTranspose) * B.conjTranspose := by
  have ht := detector_graph_factor B C hB
  have hstar : (B⁻¹*C).conjTranspose * B.conjTranspose = C.conjTranspose := by
    rw [←Matrix.conjTranspose_mul,ht]
  simp only [packetCometric,detectorCometric,Matrix.mul_add,Matrix.add_mul]
  congr 1
  calc
    C * HW⁻¹ * C.conjTranspose =
      (B*(B⁻¹*C))*HW⁻¹*((B⁻¹*C).conjTranspose*B.conjTranspose) := by rw [ht,hstar]
    _ = B*((B⁻¹*C)*HW⁻¹*(B⁻¹*C).conjTranspose)*B.conjTranspose := by
      simp only [Matrix.mul_assoc]

/-- Rectangular determinant identity with the two original source metrics. -/
theorem graph_determinant_identity {r s : ℕ} (HP : Matrix (Fin r) (Fin r) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ) (T : Matrix (Fin r) (Fin s) ℂ)
    (hP : IsUnit HP) (hW : IsUnit HW) :
    (HP⁻¹ + T*HW⁻¹*T.conjTranspose).det * HW.det =
      HP⁻¹.det * (graphGram HP HW T).det := by
  have hp := (Matrix.isUnit_iff_isUnit_det HP).mp hP
  have hw := (Matrix.isUnit_iff_isUnit_det HW).mp hW
  have hm : (HP⁻¹ + T*HW⁻¹*T.conjTranspose).det = HP⁻¹.det *
      (1 + HW⁻¹*T.conjTranspose*HP*T).det := by
    simpa only [Matrix.mul_assoc,Matrix.nonsing_inv_nonsing_inv HP hp] using
      Matrix.det_add_mul T (HW⁻¹*T.conjTranspose) (HP.isUnit_nonsing_inv_det hp)
  have he : graphGram HP HW T = HW * (1 + HW⁻¹*T.conjTranspose*HP*T) := by
    simp only [graphGram,Matrix.mul_add,Matrix.mul_one]
    simp only [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hw,Matrix.one_mul]
  rw [hm,he,Matrix.det_mul]
  ring

/-- The equality of the two gains is a conclusion, not an assumed metric
comparison or a substitution of an Euclidean source metric. -/
theorem cometric_kernel_det_cross_identity {r s : ℕ}
    (B HP : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin s) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ)
    (hB : IsUnit B) (hP : IsUnit HP) (hW : IsUnit HW) :
    (packetCometric B HP C HW).det * HW.det =
      (detectorCometric B HP).det * (graphGram HP HW (B⁻¹*C)).det := by
  rw [packetCometric_factor B HP C HW hB]
  simp only [detectorCometric,Matrix.det_mul]
  have h := graph_determinant_identity HP HW (B⁻¹*C) hP hW
  linear_combination B.det * B.conjTranspose.det * h

theorem cometric_kernel_det_ratio {r s : ℕ}
    (B HP : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin s) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ)
    (hB : IsUnit B) (hP : HP.PosDef) (hW : HW.PosDef) :
    (packetCometric B HP C HW).det / (detectorCometric B HP).det =
      (graphGram HP HW (B⁻¹*C)).det / HW.det := by
  apply (div_eq_div_iff
    (ne_of_gt (detectorCometric_posDef B HP hB hP).det_pos)
    (ne_of_gt hW.det_pos)).mpr
  simpa only [mul_comm] using cometric_kernel_det_cross_identity B HP C HW hB hP.isUnit hW.isUnit

end ArithCoh.Parshin.PrymKernelComparison
