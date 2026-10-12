module

public import RequestProject.Archimedean.ComplexFibreScalarRealChartExtension
public import RequestProject.Archimedean.WentworthComplexDiskIntegral
public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian

set_option autoImplicit false

/-! Actual original scalar bulk and dbar-energy integrals on a coordinate disk,
expressed in the literal real Cartesian field used by the disk Green formula. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarRealDiskIntegralsTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual Cartesian field is constructed from the original scalar,
original chart and a proved compact cutoff; it is not supplied as boundary data. -/
def complexFibreScalarRealDiskField
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) : Plane → ℝ :=
  complexFibreScalarRealChartExtension C σ hSmooth f j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj ∘ complexCoordinate

theorem complexFibreScalarRealDiskField_smooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ContDiff ℝ 2 (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) :=
  (contDiff_infty.mp (complexFibreScalarRealChartExtension_smooth C σ hSmooth f j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj) 2).comp_continuousLinearMap

theorem complexFibreScalarRealDisk_bulk_integral
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∫ z in Metric.closedBall (0 : ℂ) (Real.exp b),
      star (complexFibreScalarInChart C σ hSmooth f.val j.center z) *
        localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center) z) =
      ((∫ p in roundDisk b, complexFibreScalarRealDiskField C σ hSmooth f j b hBj p *
        laplace (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) p : ℝ) : ℂ) := by
  rw [integral_complex_closedDisk, ← integral_complex_ofReal]
  apply setIntegral_congr_fun (isCompact_roundDisk b).measurableSet
  intro p hp
  have hpB : complexCoordinate p ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
    simpa only [roundDisk_eq_complex_preimage, mem_preimage] using hp
  have hv := ((complexFibreScalarRealChartExtension_germ C σ hSmooth f hf j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj).filter_mono
      (nhds_le_nhdsSet hpB)).eq_of_nhds
  have hl := complexFibreScalarRealChartExtension_laplacian C σ hSmooth f hf j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj p hpB
  dsimp only
  rw [← hv, hl]
  simp only [complexFibreScalarRealDiskField, Function.comp_apply,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]

theorem complexFibreScalarRealDisk_energy_integral
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∫ z in Metric.closedBall (0 : ℂ) (Real.exp b),
      (Complex.normSq (complexFibreOriginalScalarFormCoefficient C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f) j z) : ℂ)) =
      (((∫ p in roundDisk b,
        energy (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) p) / 4 : ℝ) : ℂ) := by
  rw [integral_complex_closedDisk]
  have he : (∫ p in roundDisk b,
      (Complex.normSq (complexFibreOriginalScalarFormCoefficient C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f) j (complexCoordinate p)) : ℂ)) =
      ∫ p in roundDisk b,
        ((energy (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) p / 4 : ℝ) : ℂ) := by
    apply setIntegral_congr_fun (isCompact_roundDisk b).measurableSet
    intro p hp
    have hpB : complexCoordinate p ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
      simpa only [roundDisk_eq_complex_preimage, mem_preimage] using hp
    dsimp only
    rw [complexFibreOriginalScalarFormCoefficient_dbar C σ hSmooth f j _ (hBj hpB),
      complexFibreScalarRealChartExtension_dbar C σ hSmooth f hf j
        (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj _ hpB]
    congr 1
    exact localDbar_ofReal_normSq_eq_quarter_cartesian_energy
      ((complexFibreScalarRealChartExtension_smooth C σ hSmooth f j
        (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj).differentiable (by simp)) p
  rw [he, integral_complex_ofReal, integral_div]

end ArithCoh.Archimedean
end
