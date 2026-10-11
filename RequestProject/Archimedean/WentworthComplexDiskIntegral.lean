module

public import RequestProject.Archimedean.WentworthDiskGreen
public import RequestProject.Archimedean.WentworthCartesianHarmonic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

set_option autoImplicit false

/-! Exact complex Lebesgue/product Lebesgue transport for the genuine round
closed disk. This is a measure statement, not an identification of norms. -/
@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set

/-- The explicit Cartesian coordinate map has the actual Euclidean radius. -/
theorem norm_complexCoordinate (p : Plane) : ‖complexCoordinate p‖ = roundRadius p := by
  change ‖Complex.equivRealProdCLM.symm p‖ = _
  rw [Complex.equivRealProdCLM_symm_apply, Complex.norm_def, Complex.normSq_add_mul_I]
  rfl

theorem roundDisk_eq_complex_preimage (b : ℝ) :
    roundDisk b = complexCoordinate ⁻¹' Metric.closedBall (0 : ℂ) (Real.exp b) := by
  ext p
  simp only [roundDisk, mem_setOf_eq, mem_preimage, Metric.mem_closedBall,
    dist_zero_right, norm_complexCoordinate]

/-- Exact integration over the original Euclidean disk after the real-linear
coordinate change. Both sides use their actual Lebesgue measures. -/
theorem integral_complex_closedDisk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) (b : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) (Real.exp b), F z) =
      ∫ p in roundDisk b, F (complexCoordinate p) := by
  rw [roundDisk_eq_complex_preimage]
  exact (Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding F _).symm

end ArithCoh.Archimedean.WentworthCollar
end
