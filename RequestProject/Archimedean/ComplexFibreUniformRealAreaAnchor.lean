module

public import RequestProject.Archimedean.ComplexFibreRealAnnulusMassGraph

set_option autoImplicit false

/-!
# Uniform original geometric area anchor (independent of the datum)

The original compact chart has a positive area-weight minimum m which
depends only on the chosen genuine coordinate disk and the already
constructed smooth positive area density. The SAME m works for ALL
original smooth scalars; it is not selected separately after f.
This uniformity is essential for extending an individual circle trace
from the actual smooth scalar graph to its closed Hilbert graph.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance uniformRealAreaTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ


/-- The weight m is chosen ONCE from actual geometric compactness;
the resulting original coordinate-disk mass inequality holds for every
smooth scalar f with exactly that same m. -/
theorem exists_complexFibreUniformRealDiskAreaAnchor
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ∃ m : ℝ, 0 < m ∧
      ∀ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
        m * (∫ z in Metric.closedBall (0 : ℂ) (Real.exp b),
          (f.val ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z)).re ^ 2) ≤
          ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 := by
  obtain ⟨m, hm, hweight⟩ :=
    complexFibreSmoothAreaDensity_closedDisk_pos_lower
      C σ hSmooth A j b hBj
  refine ⟨m, hm, ?_⟩
  intro f
  let φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j
  let B := Metric.closedBall (0 : ℂ) (Real.exp b)
  have hφ : ContinuousOn φ.symm B := φ.symm.continuousOn.mono hBj
  have hscalar : ContinuousOn
      (fun z : ℂ => (f.val (φ.symm z)).re) B :=
    (Complex.continuous_re.comp
      (complexFibreSmoothScalar_continuous C σ hSmooth f)).comp_continuousOn hφ
  have hS : IntegrableOn
      (fun z : ℂ => (f.val (φ.symm z)).re ^ 2) B :=
    (hscalar.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hA : ContinuousOn (A.weight j) B :=
    (A.smooth j).continuousOn.mono hBj
  have hAS : IntegrableOn (fun z : ℂ =>
      A.weight j z * (f.val (φ.symm z)).re ^ 2) B :=
    (hA.mul (hscalar.pow 2)).integrableOn_compact (isCompact_closedBall _ _)
  have hlocal :
      m * (∫ z in B, (f.val (φ.symm z)).re ^ 2) ≤
        ∫ z in B, A.weight j z * (f.val (φ.symm z)).re ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      (hS.const_mul m) hAS (isCompact_closedBall _ _).measurableSet
      (fun z hz => mul_le_mul_of_nonneg_right
        (hweight z hz) (sq_nonneg _))
  have hglobal :
      (∫ p in φ.symm '' B, (f.val p).re ^ 2
        ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) ≤
        ∫ p, (f.val p).re ^ 2
          ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A := by
    have hInt := complexFibreSmoothScalar_realSq_global_integrable
      C σ hSmooth P A f
    exact setIntegral_le_integral (s := φ.symm '' B) hInt
      (ae_of_all _ (fun p => sq_nonneg ((f.val p).re)))
  calc
    m * (∫ z in B, (f.val (φ.symm z)).re ^ 2) ≤
        ∫ z in B, A.weight j z * (f.val (φ.symm z)).re ^ 2 := hlocal
    _ = ∫ p in φ.symm '' B, (f.val p).re ^ 2
          ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A :=
      (complexFibreSmoothScalar_realSq_compactChart_integral
        C σ hSmooth P A f j B (isCompact_closedBall _ _) hBj).symm
    _ ≤ ∫ p, (f.val p).re ^ 2
          ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A := hglobal
    _ ≤ ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 :=
      complexFibreSmoothScalar_realSq_integral_le_areaL2_norm_sq
        C σ hSmooth P A f

/-- The uniform geometric anchor transfers from the original complex
coordinate disk to the actual real Cartesian annulus of each field.
The positive m depends on P,A,j,b but NOT on f or the inner radii. -/
theorem exists_complexFibreUniformRealAnnulusAreaAnchor
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (a c : ℝ), c ≤ b →
      ∀ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
        m * (∫ z in WentworthCollar.roundAnnulus a c,
          (complexFibreScalarRealDiskField C σ hSmooth
            (complexFibreSmoothScalarRealPart C σ hSmooth f)
            j b hBj z) ^ 2) ≤
          ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 := by
  obtain ⟨m, hm, hDisk⟩ :=
    exists_complexFibreUniformRealDiskAreaAnchor
      C σ hSmooth P A j b hBj
  refine ⟨m, hm, ?_⟩
  intro a c hcb f
  have hMass :=
    complexFibreSmoothScalar_realPart_annulus_mass_le_originalDisk
      C σ hSmooth f j a c b hcb hBj
  exact (mul_le_mul_of_nonneg_left hMass hm.le).trans (hDisk f)

end ArithCoh.Archimedean
end
