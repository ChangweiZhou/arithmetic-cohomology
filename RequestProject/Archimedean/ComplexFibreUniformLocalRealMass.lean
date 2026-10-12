module

public import RequestProject.Archimedean.ComplexFibreUniformRealAreaAnchor

set_option autoImplicit false

/-!
# Uniform local mass bound on the prescribed original geometric disk

The earlier global L² anchor is insufficient to show zero boundary trace
of a disk-vanishing completed variation: the global scalar can be nonzero
outside that disk. We now retain the ACTUAL local restricted Borel-area
integral on the right-hand side. The same positive lower area-density
constant works for every original smooth scalar and every interior
annulus. No hypothesis asserting a trace theorem or L² comparison is
supplied by the caller.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance localRealDiskMassTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance localRealDiskMassMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance localRealDiskMassBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩


/-- The positive area constant is selected independently of f and
controls the original smooth real mass on the WHOLE coordinate disk by
the original Borel-area integral RESTRICTED TO THAT SAME DISK.
This locality is essential for zero-trace arguments. -/
theorem exists_complexFibreUniformLocalRealDiskMass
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
          ∫ p in
            (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm ''
              Metric.closedBall (0 : ℂ) (Real.exp b),
            (f.val p).re ^ 2
              ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A := by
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
  calc
    m * (∫ z in B, (f.val (φ.symm z)).re ^ 2) ≤
        ∫ z in B, A.weight j z * (f.val (φ.symm z)).re ^ 2 := hlocal
    _ = ∫ p in φ.symm '' B, (f.val p).re ^ 2
          ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A :=
      (complexFibreSmoothScalar_realSq_compactChart_integral
        C σ hSmooth P A f j B (isCompact_closedBall _ _) hBj).symm

/-- This uniform LOCAL original disk estimate also controls the genuine
Cartesian real smooth field on every annulus inside the disk.
The L² integral is restricted to the same original disk on the curve,
not to the entire compact surface. -/
theorem exists_complexFibreUniformLocalRealAnnulusMass
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ∃ m : ℝ, 0 < m ∧ ∀ (a c : ℝ), c ≤ b →
      ∀ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
        m * (∫ z in WentworthCollar.roundAnnulus a c,
          (complexFibreScalarRealDiskField C σ hSmooth
            (complexFibreSmoothScalarRealPart C σ hSmooth f)
            j b hBj z) ^ 2) ≤
          ∫ p in
            (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm ''
              Metric.closedBall (0 : ℂ) (Real.exp b),
            (f.val p).re ^ 2
              ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A := by
  obtain ⟨m, hm, hDisk⟩ :=
    exists_complexFibreUniformLocalRealDiskMass
      C σ hSmooth P A j b hBj
  refine ⟨m, hm, ?_⟩
  intro a c hcb f
  have hMass := complexFibreSmoothScalar_realPart_annulus_mass_le_originalDisk
    C σ hSmooth f j a c b hcb hBj
  exact (mul_le_mul_of_nonneg_left hMass hm.le).trans (hDisk f)

end ArithCoh.Archimedean
end
