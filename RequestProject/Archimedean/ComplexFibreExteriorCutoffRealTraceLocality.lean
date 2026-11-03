module

public import RequestProject.Archimedean.ComplexFibreExteriorCutoffAnnulusOne
public import RequestProject.Archimedean.ComplexFibreCompletedAnnularRealTraceLocality

set_option autoImplicit false

/-!
# The actual exterior cutoff's smooth trace equals the completed trace

The completed minimizer input is compared to the original smooth scalar
F produced by χ*g in the original scalar-area L² space. On a genuine
OPEN annulus strictly outside the cutoff's exterior radius, χ=1 by
the proved geometric separation. Hence their ORIGINAL restricted
scalar L² inputs coincide. The already constructed completed
annulus trace-locality theorem then identifies the REAL Haar-L²
circle traces at the outer boundary of that annulus.

No new PDE or operator compatibility hypothesis is introduced.
The cutoff multiplier equality is the precise theorem delivered
by the actual smooth exterior realization.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance exteriorTraceCutoffTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance exteriorTraceCutoffMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance exteriorTraceCutoffBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local instance exteriorTraceCutoffNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The actual original scalar-area L² input of g agrees with the
original smooth scalar F on every genuine open annulus outside the
threshold r where the constructed exterior multiplier equals one.
This uses the genuine Lp restriction map and the original smooth
input representation. -/
theorem complexFibreExteriorCutoff_annularInput_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r a b : ℝ) (hra : r < a) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G) (χ F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hone : ∀ᶠ p in 𝓝ˢ
      ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.ball (0 : ℂ) (Real.exp r))ᶜ, χ.val p = 1)
    (hF : complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =
      complexFibreScalarAreaL2Multiplier C σ hSmooth P A χ
        (complexFibreScalarEnergyInput C σ hSmooth P A g)) :
    complexFibreScalarOpenAnnulusRestriction C σ hSmooth P A j a b g =
      complexFibreScalarOpenAnnulusRestriction C σ hSmooth P A j a b
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A F) := by
  let S := complexFibreOriginalOpenAnnulus C σ hSmooth j a b
  let u := complexFibreScalarEnergyInput C σ hSmooth P A g
  let f := complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F
  have hOpen : MeasurableSet S :=
    (complexFibreOriginalOpenAnnulus_isOpen
      C σ hSmooth j a b hBj).measurableSet
  have honeS : ∀ p ∈ S, χ.val p = 1 :=
    complexFibreExteriorCutoff_one_on_openAnnulus
      C σ hSmooth j r a b hra hab hBj χ hone
  have hProd : f =ᵐ[μ] (fun p => χ.val p * u p) := by
    change complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =ᵐ[μ]
      (fun p => χ.val p * u p)
    rw [hF]
    exact complexFibreScalarAreaL2Multiplier_ae
      C σ hSmooth P A χ u
  have hLocal : f =ᵐ[μ.restrict S] u := by
    filter_upwards [hProd.restrict, ae_restrict_mem hOpen]
      with p he hp
    simpa only [honeS p hp, one_mul] using he
  change LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2 S u =
    LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2 S
      (complexFibreScalarEnergyInput C σ hSmooth P A
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A F))
  rw [complexFibreScalarEnergyInput_ofSmooth]
  apply Lp.ext
  filter_upwards
    [LpToLpRestrictCLM_coeFn ℂ S u,
      LpToLpRestrictCLM_coeFn ℂ S f, hLocal]
    with p hu hf hEq
  exact hu.trans (hEq.symm.trans hf.symm)

/-- The completed original REAL circle trace of g is precisely the
ordinary geometric real Haar-L² trace of its actual smooth exterior
cutoff realization F on every circle lying strictly OUTSIDE the
cutoff's closed-exterior threshold. -/
theorem complexFibreExteriorCutoff_realCircleTrace_eq_smooth
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r a b : ℝ) (hra : r < a) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G) (χ F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hone : ∀ᶠ p in 𝓝ˢ
      ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.ball (0 : ℂ) (Real.exp r))ᶜ, χ.val p = 1)
    (hF : complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =
      complexFibreScalarAreaL2Multiplier C σ hSmooth P A χ
        (complexFibreScalarEnergyInput C σ hSmooth P A g)) :
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j b hBj g =
      complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj F := by
  have hr := complexFibreExteriorCutoff_annularInput_eq
    C σ hSmooth P A j r a b hra hab hBj g χ F hone hF
  have htrace := complexFibreIntegratedRealTrace_eq_of_openAnnulusInput_eq
    C σ hSmooth P A j a b hab hBj g
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A F) hr
  rw [complexFibreIntegratedRealCircleTraceAt_ofSmooth] at htrace
  exact htrace

end ArithCoh.Archimedean
end
