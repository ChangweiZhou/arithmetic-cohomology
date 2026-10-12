module

public import RequestProject.Archimedean.ComplexFibreRealAreaL2NormAnchor
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealDiskEnergyBound
public import RequestProject.Archimedean.WentworthRoundDiskRadialAverageAnchor

set_option autoImplicit false

/-!
# The actual smooth real field's annular value mass versus global scalar L²

The constructed Cartesian real disk field is *exactly* the original
real scalar in the original frame chart on the closed disk. The equality
follows from the compact-chart extension's proved germ and actual
Euclidean/complex measure equivalence. Thus the radial-average anchor
is attached to the original scalar L², not a supplied model density.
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
local instance realAnnularMassTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ


/-- On the entire genuine closed disk, the original smooth real
Cartesian extension has exactly the original scalar's real value.
This is derived from the original extension germ, not a supplied
boundary-value equality. -/
theorem complexFibreScalarRealDiskField_eq_original_real
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (z : Plane) (hz : z ∈ roundDisk b) :
    complexFibreScalarRealDiskField C σ hSmooth f j b hBj z =
      (f.val ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm
        (complexCoordinate z))).re := by
  have hzB : complexCoordinate z ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
    simpa only [roundDisk_eq_complex_preimage, mem_preimage] using hz
  have hG := (complexFibreScalarRealChartExtension_germ C σ hSmooth f hf j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj).self_of_nhdsSet hzB
  have hRe := congrArg Complex.re hG
  simpa only [complexFibreScalarRealDiskField, Function.comp_apply,
    complexFibreScalarInChart, Complex.ofReal_re] using hRe

/-- Every inner Euclidean round annulus is contained in the enclosing
outer round disk. No hidden equivalence of norms on ℝ × ℝ is used. -/
theorem roundAnnulus_subset_larger_roundDisk
    (a c b : ℝ) (hcb : c ≤ b) :
    roundAnnulus a c ⊆ roundDisk b := by
  intro z hz
  exact hz.2.trans (Real.exp_le_exp.mpr hcb)

/-- The actual Cartesian real annular mass of the original smooth
real part is bounded by the unweighted real scalar mass over the
original chart's closed complex disk. -/
theorem complexFibreSmoothScalar_realPart_annulus_mass_le_originalDisk
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (a c b : ℝ) (hcb : c ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    (∫ z in roundAnnulus a c,
      (complexFibreScalarRealDiskField C σ hSmooth
        (complexFibreSmoothScalarRealPart C σ hSmooth f)
        j b hBj z) ^ 2) ≤
      ∫ z in Metric.closedBall (0 : ℂ) (Real.exp b),
        (f.val ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z)).re ^ 2 := by
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  let u := complexFibreScalarRealDiskField C σ hSmooth r j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj
  have hMono :
      (∫ z in roundAnnulus a c, (u z) ^ 2) ≤
        ∫ z in roundDisk b, (u z) ^ 2 := by
    have hint : IntegrableOn (fun z : Plane => (u z) ^ 2) (roundDisk b) :=
      (hu.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_roundDisk b)
    exact setIntegral_mono_set hint
      (Eventually.of_forall (fun z => sq_nonneg (u z)))
      (ae_of_all _ (fun z hz => roundAnnulus_subset_larger_roundDisk a c b hcb hz))
  have hr : ∀ p, (r.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth f
  have hPoint (z : Plane) (hz : z ∈ roundDisk b) :
      u z = (f.val ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm
        (complexCoordinate z))).re := by
    change complexFibreScalarRealDiskField C σ hSmooth r j b hBj z = _
    rw [complexFibreScalarRealDiskField_eq_original_real
      C σ hSmooth r hr j b hBj z hz]
    dsimp only [r]
    simp only [complexFibreSmoothScalarRealPart_apply, Complex.ofReal_re]
  have hDisk :
      (∫ z in roundDisk b, (u z) ^ 2) =
      ∫ z in Metric.closedBall (0 : ℂ) (Real.exp b),
        (f.val ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z)).re ^ 2 := by
    rw [integral_complex_closedDisk]
    apply setIntegral_congr_fun (isCompact_roundDisk b).measurableSet
    intro z hz
    exact congrArg (fun x : ℝ => x ^ 2) (hPoint z hz)
  exact hMono.trans_eq hDisk

/-- Produce the original geometric positive area constant, and deduce
a full scalar-area L² bound for the actual real Cartesian annulus mass.
The constant is independent of the chosen original smooth datum f. -/
theorem complexFibreSmoothScalar_realPart_annulus_mass_le_areaL2
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (a c b : ℝ) (hcb : c ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ∃ m : ℝ, 0 < m ∧
      m * (∫ z in roundAnnulus a c,
        (complexFibreScalarRealDiskField C σ hSmooth
          (complexFibreSmoothScalarRealPart C σ hSmooth f)
          j b hBj z) ^ 2) ≤
        ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 := by
  obtain ⟨m, hm, hDisk⟩ :=
    complexFibreSmoothScalar_realSq_closedDisk_le_areaL2
      C σ hSmooth P A f j b hBj
  refine ⟨m, hm, ?_⟩
  have hann := complexFibreSmoothScalar_realPart_annulus_mass_le_originalDisk
    C σ hSmooth f j a c b hcb hBj
  exact (mul_le_mul_of_nonneg_left hann hm.le).trans hDisk

end ArithCoh.Archimedean
end
