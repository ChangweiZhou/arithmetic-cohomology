import RequestProject.Archimedean.ThetaFamily.OriginalDivisorPhysicalTwoFrameData
import RequestProject.Archimedean.ThetaFamily.ScalarAnalyticFibreSections
import RequestProject.Archimedean.ThetaFamily.MovingDivisorJointRegularity

/-!
# Analyticity of the actual physical divisor-family transition

The atlas is inherited from the original complex curve and the actual open
parameter disk. On the physical overlap the parameter and chart coordinate
satisfy the proved separation bounds. The original jointly analytic logarithm
and exponential therefore give the analytic-germ predicate of the actual
constructed two-frame data. No gauge or differential equation is introduced.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Set Metric TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance physicalTransitionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The same inherited product atlas used by the actual analytic slice receiver.
The raw parameter subtype is definitionally the existing open-disk subtype. -/
def originalDivisorPhysicalChartedSpace (r : ℝ) :
    ChartedSpace (ModelProd ℂ ℂ) (originalDivisorPhysicalBase C σ r) := by
  letI := complexFibreChartedSpace C σ hSmooth
  exact inferInstanceAs (ChartedSpace (ModelProd ℂ ℂ)
    (ScalarAnalyticFibreSections.originalCurveProduct C σ r))

variable (p : ComplexRationalPoint C σ)
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "T" => tensorScheme C σ hSmooth p
local notation "J" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O i

/-- The ambient representative is analytic precisely on the actual product overlap. -/
theorem originalDivisorPhysicalTransition_contMDiffOn
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target) :
    letI := originalDivisorPhysicalChartedSpace C σ hSmooth r
    ContMDiffOn ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))) (𝓘(ℂ, ℂ)) ω
      (fun x : originalDivisorPhysicalBase C σ r =>
        Complex.exp (((2 : ℂ) * Real.pi * Complex.I) *
          divisorLogCocycle x.2.val ((φ) x.1)))
      ((originalDivisorPhysicalCover C σ hSmooth p r hr hsub false ⊓
        originalDivisorPhysicalCover C σ hSmooth p r hr hsub true :
          Opens (originalDivisorPhysicalBase C σ r)) : Set (originalDivisorPhysicalBase C σ r)) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI : IsManifold (𝓘(ℂ, ℂ)) ω (ComplexRationalPoint C σ) :=
    abelCurve_complexManifold C σ hSmooth
  letI := originalDivisorPhysicalChartedSpace C σ hSmooth r
  letI : ChartedSpace ℂ (OriginalDivisorPhysicalParameterDisk r) :=
    inferInstanceAs (ChartedSpace ℂ (ScalarAnalyticFibreSections.parameterDisk r))
  intro x hx
  have hxphysical : x.1 ∈ movingDivisorLogOverlap C σ hSmooth p r hr hsub := hx
  have hxsource : x.1 ∈ (φ).source := hxphysical.1.1
  have hzlower : r / 2 < ‖(φ) x.1‖ :=
    (movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p r hr hsub
      ((φ).map_source hxsource)).mp
      (by simpa only [(φ).left_inv hxsource] using hxphysical.2)
  have hchart : ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) ω (φ) x.1 := by
    have H := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (i).center)
      (show x.1 ∈ (chartAt ℂ (i).center).source from hxsource.1)
    exact H
  have hparameter : ContMDiffAt ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))) (𝓘(ℂ, ℂ)) ω
      (fun y : originalDivisorPhysicalBase C σ r => y.2.val) x :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (n := ω)
      (U := ScalarAnalyticFibreSections.parameterDisk r)).contMDiffAt.comp x contMDiffAt_snd
  have hcurve : ContMDiffAt ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))) (𝓘(ℂ, ℂ)) ω
      (fun y : originalDivisorPhysicalBase C σ r => (φ) y.1) x :=
    hchart.comp x contMDiffAt_fst
  have hpair : ContMDiffAt ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ))) (𝓘(ℂ, ℂ × ℂ)) ω
      (fun y : originalDivisorPhysicalBase C σ r => (y.2.val, (φ) y.1)) x :=
    hparameter.prodMk_space hcurve
  have hlog := divisorLogCocycle_analyticAt_joint C σ hSmooth p r hr hsub
    x.2.property hzlower.le
  have hexp : ContDiffAt ℂ ω
      (fun w : ℂ × ℂ => Complex.exp (((2 : ℂ) * Real.pi * Complex.I) *
        divisorLogCocycle w.1 w.2)) (x.2.val, (φ) x.1) :=
    Complex.contDiff_exp.contDiffAt.comp _
      (contDiffAt_const.mul (hlog.contDiffAt (n := ω)))
  exact (hexp.contMDiffAt.comp x hpair).contMDiffWithinAt

/-- Analyticity is proved for the transition of the actual constructed Data,
with the single original atlas origin made explicit in the statement. -/
theorem originalDivisorPhysicalTwoFrameData_transition_analytic
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((J).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (J).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (hmem : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈ (T).basicOpen v) :
    letI := originalDivisorPhysicalChartedSpace C σ hSmooth r
    (ScalarAnalyticFibreSections.analyticGerms (M := originalDivisorPhysicalBase C σ r)
      ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ)))).pred
      (originalDivisorPhysicalTwoFrameData C σ hSmooth p b v τ hτ hι r hr hsub hmem).transition := by
  letI := originalDivisorPhysicalChartedSpace C σ hSmooth r
  exact ScalarAnalyticFibreSections.analyticGerms_of_contMDiffOn
    (M := originalDivisorPhysicalBase C σ r)
    ((𝓘(ℂ, ℂ)).prod (𝓘(ℂ, ℂ)))
    (originalDivisorPhysicalCover C σ hSmooth p r hr hsub false ⊓
      originalDivisorPhysicalCover C σ hSmooth p r hr hsub true)
    (fun x : originalDivisorPhysicalBase C σ r =>
      Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle x.2.val ((φ) x.1)))
    (originalDivisorPhysicalTransition_contMDiffOn C σ hSmooth p r hr hsub)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
