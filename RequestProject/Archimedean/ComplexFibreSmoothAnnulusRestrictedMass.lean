module

public import RequestProject.Archimedean.WentworthComplexAnnulusMeasure
public import RequestProject.Archimedean.ComplexFibreSmoothRestrictedRealArea
public import RequestProject.Archimedean.ComplexFibreRealAnnulusMassGraph

set_option autoImplicit false

/-!
# Local annular mass for the actual smooth scalar and original Borel-area L²

The reference set is an OPEN original-coordinate annulus. Every strictly
interior CLOSED Cartesian annulus is controlled by its literal original
Borel-area L² restriction. A single positive chart-weight lower bound is
chosen independently of the smooth scalar and of the interior radii.
This is the value-mass input for true trace locality.
-/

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
local instance annularMassTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance annularMassMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance annularMassBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Actual inverse-chart image of the physical OPEN complex annulus. -/
def complexFibreOriginalOpenAnnulus
    (j : ComplexFibreLineFrameChartIndex C σ O) (a b : ℝ) :
    Set (ComplexRationalPoint C σ) :=
  (complexFibreLineFrameChart C σ hSmooth O j).symm ''
    {z : ℂ | Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b}

/-- Cartesian annular mass of the constructed smooth real part is
exactly the original smooth scalar's real squared coordinate mass. -/
theorem complexFibreSmoothScalar_realPart_annular_mass_eq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (s t b : ℝ) (htb : t ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∫ p in roundAnnulus s t,
      (complexFibreScalarRealDiskField C σ hSmooth
        (complexFibreSmoothScalarRealPart C σ hSmooth f)
        j b hBj p) ^ 2) =
    ∫ z in closedComplexAnnulus s t,
      (f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm z)).re ^ 2 := by
  rw [integral_complex_closedAnnulus]
  apply setIntegral_congr_fun (measurableSet_roundAnnulus s t)
  intro p hp
  have hpDisk : p ∈ roundDisk b :=
    roundAnnulus_subset_larger_roundDisk s t b htb hp
  rw [complexFibreScalarRealDiskField_eq_original_real
    C σ hSmooth (complexFibreSmoothScalarRealPart C σ hSmooth f)
    (complexFibreSmoothScalarRealPart_im C σ hSmooth f)
    j b hBj p hpDisk]
  simp only [complexFibreSmoothScalarRealPart_apply, Complex.ofReal_re]

/-- Uniform geometric lower bound for every original smooth scalar
on every compact annulus inside the same fixed OPEN physical annulus.
The right side is the ACTUAL area-L² restriction, not an abstract
chart measure or global L² norm. -/
theorem exists_complexFibreSmoothRealAnnulusRestrictedMassBound
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (s t : ℝ), a < s → t < b →
      ∀ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
        m * (∫ p in roundAnnulus s t,
          (complexFibreScalarRealDiskField C σ hSmooth
            (complexFibreSmoothScalarRealPart C σ hSmooth f)
            j b hBj p) ^ 2) ≤
          ‖LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ
            (complexFibreGlobalAreaMeasure C σ hSmooth O P A) 2
            (complexFibreOriginalOpenAnnulus C σ hSmooth j a b)
              (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)‖ ^ 2 := by
  obtain ⟨m, hm, hWeight⟩ :=
    complexFibreSmoothAreaDensity_closedDisk_pos_lower
      C σ hSmooth A j b hBj
  refine ⟨m, hm, ?_⟩
  intro s t has htb f
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  let B : Set ℂ := closedComplexAnnulus s t
  let S := complexFibreOriginalOpenAnnulus C σ hSmooth j a b
  have hBc : IsCompact B := closedComplexAnnulus_isCompact s t
  have hBd : B ⊆ Metric.closedBall (0 : ℂ) (Real.exp b) :=
    (closedComplexAnnulus_subset_closedDisk s t).trans
      (Metric.closedBall_subset_closedBall (Real.exp_le_exp.mpr htb.le))
  have hBt : B ⊆ φ.target := hBd.trans hBj
  have hSub : φ.symm '' B ⊆ S :=
    Set.image_mono (closedComplexAnnulus_subset_openAnnulus
      a s t b has htb)
  have hφ : ContinuousOn φ.symm B := φ.symm.continuousOn.mono hBt
  have hReal : ContinuousOn (fun z : ℂ => (f.val (φ.symm z)).re) B :=
    (Complex.continuous_re.comp
      (complexFibreSmoothScalar_continuous C σ hSmooth f)).comp_continuousOn hφ
  have hVal : IntegrableOn (fun z : ℂ => (f.val (φ.symm z)).re ^ 2) B :=
    (hReal.pow 2).integrableOn_compact hBc
  have hWt : ContinuousOn (A.weight j) B :=
    (A.smooth j).continuousOn.mono hBt
  have hWV : IntegrableOn
      (fun z : ℂ => A.weight j z * (f.val (φ.symm z)).re ^ 2) B :=
    (hWt.mul (hReal.pow 2)).integrableOn_compact hBc
  have hWeightMass :
      m * (∫ z in B, (f.val (φ.symm z)).re ^ 2) ≤
        ∫ z in B, A.weight j z * (f.val (φ.symm z)).re ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hVal.const_mul m) hWV
      hBc.isClosed.measurableSet
      (fun z hz => mul_le_mul_of_nonneg_right
        (hWeight z (hBd hz)) (sq_nonneg _))
  have hLocal := complexFibreSmoothScalar_realSq_compactChart_integral
    C σ hSmooth P A f j B hBc hBt
  have hBig :
      (∫ p in φ.symm '' B, (f.val p).re ^ 2
        ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) ≤
      (∫ p in S, (f.val p).re ^ 2
        ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) :=
    setIntegral_mono_set
      (complexFibreSmoothScalar_realSq_global_integrable
        C σ hSmooth P A f).integrableOn
      (Eventually.of_forall (fun p => sq_nonneg ((f.val p).re)))
      hSub.eventuallySubset
  have hLp := complexFibreSmoothScalar_realSq_setIntegral_le_restrictedL2
    C σ hSmooth P A f S
  calc
    m * (∫ p in roundAnnulus s t,
      (complexFibreScalarRealDiskField C σ hSmooth
        (complexFibreSmoothScalarRealPart C σ hSmooth f)
        j b hBj p) ^ 2) =
        m * (∫ z in B, (f.val (φ.symm z)).re ^ 2) := by
      rw [complexFibreSmoothScalar_realPart_annular_mass_eq
        C σ hSmooth f j s t b htb.le]
    _ ≤ ∫ z in B, A.weight j z * (f.val (φ.symm z)).re ^ 2 :=
      hWeightMass
    _ = ∫ p in φ.symm '' B, (f.val p).re ^ 2
        ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A := hLocal.symm
    _ ≤ ∫ p in S, (f.val p).re ^ 2
        ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A := hBig
    _ ≤ ‖LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ
      (complexFibreGlobalAreaMeasure C σ hSmooth O P A) 2 S
        (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)‖ ^ 2 := hLp

end ArithCoh.Archimedean
end
