module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletGlobalHarmonicity
public import RequestProject.Archimedean.ComplexFibreRealHarmonicExteriorSpace
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealLaplacian

/-! Actual global smooth real harmonic exterior realizations of the genuine
constrained minimizers. The exact multiplier identity retains the completed
input needed for the later trace-locality argument. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance dirichletExteriorRealizationTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance dirichletExteriorRealizationMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dirichletExteriorRealizationBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance dirichletExteriorRealizationGraphNormedSpace : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
variable (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a b : ℝ)
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a
local notation "S" => Set.compl (Set.image
  (OpenPartialHomeomorph.symm (complexFibreLineFrameChart C σ hSmooth O j))
  (Metric.ball (0 : ℂ) (Real.exp b)))

/-- The original smooth real projection belongs to the actual harmonic
exterior vector space whenever its actual complex Laplacian vanishes there. -/
theorem complexFibreSmoothScalarRealPart_mem_harmonicExterior
    (F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hF : ∀ p, p ∈ S → (complexFibreSmoothScalarLaplacian C σ hSmooth A F).val p = 0) :
    complexFibreSmoothScalarRealPart C σ hSmooth F ∈
      complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j b := by
  rw [mem_complexFibreRealHarmonicExteriorSpace]
  refine ⟨complexFibreSmoothScalarRealPart_im C σ hSmooth F, ?_⟩
  intro p hp
  rw [complexFibreSmoothScalarLaplacian_realPart,
    complexFibreSmoothScalarRealPart_apply, hF p hp, Complex.zero_re, Complex.ofReal_zero]

/-- Every genuine exterior Euler minimizer admits an original global smooth
real harmonic realization on any strictly smaller closed exterior. -/
theorem complexFibreScalarDirichletEuler_exterior_realization
    (hab : a < b)
    (hBj : closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0) :
    ∃ χ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      tsupport χ.val ⊆ complexFibreScalarDirichletExteriorOpen C σ hSmooth j a ∧
      (∀ᶠ p in 𝓝ˢ S, χ.val p = 1) ∧
      (∀ p, (χ.val p).im = 0 ∧ (χ.val p).re ∈ Icc (0 : ℝ) 1) ∧
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =
        complexFibreScalarAreaL2Multiplier C σ hSmooth P A χ
          (complexFibreScalarEnergyInput C σ hSmooth P A g) ∧
      complexFibreSmoothScalarRealPart C σ hSmooth F ∈
        complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j b := by
  obtain ⟨χ, hsupp, hone, hreal⟩ :=
    exists_complexFibreSmoothScalar_exteriorCutoff C σ hSmooth j a b hab hBj
  obtain ⟨F, hF⟩ := complexFibreScalarDirichletEuler_cutoff_smooth_scalar
    C σ hSmooth P A j a g hEuler χ hsupp
  refine ⟨χ, F, hsupp, hone, hreal, hF, ?_⟩
  apply complexFibreSmoothScalarRealPart_mem_harmonicExterior C σ hSmooth P A j b F
  intro p hp
  exact complexFibreScalarDirichletEuler_smooth_realization_laplacian_zero
    C σ hSmooth P A j a g hEuler χ F hF p
    (complexFibreScalarDirichlet_closedExterior_subset C σ hSmooth j a b hab hBj hp)
    (Filter.Eventually.filter_mono (nhds_le_nhdsSet hp) hone)

/-- For every original smooth datum, the constructed constrained minimizer
and an actual global smooth real harmonic exterior representative coexist
with the genuine energy bound and exact completed-input multiplier identity. -/
theorem complexFibreScalarDirichletSmoothDatum_exterior_realization
    (hab : a < b)
    (hBj : closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ∃ g : G,
      g - complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f ∈ V ∧
      (∀ w : V, inner ℂ (D g) (D (w : G)) = 0) ∧
      ‖D g‖ ≤ ‖D (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ∧
      ∃ χ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
        tsupport χ.val ⊆ complexFibreScalarDirichletExteriorOpen C σ hSmooth j a ∧
        (∀ᶠ p in 𝓝ˢ S, χ.val p = 1) ∧
        (∀ p, (χ.val p).im = 0 ∧ (χ.val p).re ∈ Icc (0 : ℝ) 1) ∧
        complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =
          complexFibreScalarAreaL2Multiplier C σ hSmooth P A χ
            (complexFibreScalarEnergyInput C σ hSmooth P A g) ∧
        complexFibreSmoothScalarRealPart C σ hSmooth F ∈
          complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j b := by
  refine Exists.imp (fun g hg => ?_)
    (complexFibreScalarDirichletMinimizer_smooth_exists C σ hSmooth P A j a f)
  exact ⟨hg.1, hg.2.1, hg.2.2,
    complexFibreScalarDirichletEuler_exterior_realization
      C σ hSmooth P A j a b hab hBj g hg.2.1⟩

end ArithCoh.Archimedean
end
