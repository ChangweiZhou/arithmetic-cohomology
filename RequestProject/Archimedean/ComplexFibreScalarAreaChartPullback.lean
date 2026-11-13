module

public import RequestProject.Archimedean.ComplexFibreScalarAreaL2Equivalence
public import RequestProject.Archimedean.L2DominatedMeasurePullback

/-!
# Direct weighted-chart localization of the actual scalar area L2 space

Each original inverse-chart pushforward is bounded by the global finite sum.
The resulting pullback is defined directly on global scalar a.e. classes and
is contractive into the actual partition/area-weighted chart measure. Its a.e.
formula is literal composition by the actual inverse chart, with no change of
the original partition or global Hilbert carrier.

Passing from this weighted chart L2 space to the unweighted compact cutoff
coordinate, and cancellation in the weak scalar PDE, remain subsequent steps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarAreaChartPullbackPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarAreaChartPullbackPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarAreaChartPullbackPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The actual chart pushforward is one nonnegative summand of the already
constructed global area measure. -/
theorem complexFibreChartAreaPushforward_le_global (i : P.frames) :
    Measure.map (complexFibreLineFrameChart C σ hSmooth O i.val).symm
        (complexFibreChartAreaMeasure C σ hSmooth O P A i) ≤
      complexFibreGlobalAreaMeasure C σ hSmooth O P A := by
  classical
  let summand : P.frames → Measure (ComplexRationalPoint C σ) := fun j =>
    Measure.map (complexFibreLineFrameChart C σ hSmooth O j.val).symm
      (complexFibreChartAreaMeasure C σ hSmooth O P A j)
  change summand i ≤ ∑ j : P.frames, summand j
  exact Finset.single_le_sum (f := summand)
    (fun j _ => (Measure.zero_le (summand j)))
    (Finset.mem_univ i)

/-- A global scalar null-set equality remains valid after literal pullback
to the actual weighted chart measure. -/
theorem complexFibreScalarAreaChart_ae_of_ae (i : P.frames)
    {f g : ComplexRationalPoint C σ → ℂ}
    (hfg : f =ᵐ[complexFibreGlobalAreaMeasure C σ hSmooth O P A] g) :
    (f ∘ (complexFibreLineFrameChart C σ hSmooth O i.val).symm) =ᵐ[
        complexFibreChartAreaMeasure C σ hSmooth O P A i]
      (g ∘ (complexFibreLineFrameChart C σ hSmooth O i.val).symm) := by
  let ν : Measure ℂ := complexFibreChartAreaMeasure C σ hSmooth O P A i
  let μ : Measure (ComplexRationalPoint C σ) :=
    complexFibreGlobalAreaMeasure C σ hSmooth O P A
  let φ : ℂ → ComplexRationalPoint C σ :=
    (complexFibreLineFrameChart C σ hSmooth O i.val).symm
  have hφ : AEMeasurable φ ν :=
    complexFibreChartAreaInverse_aemeasurable C σ hSmooth O P A i
  have hdom : Measure.map φ ν ≤ μ :=
    complexFibreChartAreaPushforward_le_global C σ hSmooth P A i
  have hmap : ∀ᵐ p ∂Measure.map φ ν, f p = g p :=
    ae_mono (μ := Measure.map φ ν) (ν := μ) hdom hfg
  change ∀ᵐ z ∂ν, f (φ z) = g (φ z)
  exact ae_of_ae_map (μ := ν) (f := φ) (p := fun p => f p = g p) hφ hmap

/-- Literal pullback of actual scalar area-L2 classes, with norm at most one. -/
def complexFibreScalarAreaChartPullback (i : P.frames) :
    Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) →L[ℂ]
      Lp ℂ 2 (complexFibreChartAreaMeasure C σ hSmooth O P A i) :=
  l2DominatedPullbackCLM
    (complexFibreChartAreaMeasure C σ hSmooth O P A i)
    (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
    (complexFibreLineFrameChart C σ hSmooth O i.val).symm
    (complexFibreChartAreaInverse_aemeasurable C σ hSmooth O P A i)
    (complexFibreChartAreaPushforward_le_global C σ hSmooth P A i)

theorem complexFibreScalarAreaChartPullback_ae (i : P.frames)
    (f : Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)) :
    complexFibreScalarAreaChartPullback C σ hSmooth P A i f =ᵐ[
        complexFibreChartAreaMeasure C σ hSmooth O P A i]
      f ∘ (complexFibreLineFrameChart C σ hSmooth O i.val).symm :=
  l2DominatedPullbackCLM_ae
    (complexFibreChartAreaMeasure C σ hSmooth O P A i)
    (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
    (complexFibreLineFrameChart C σ hSmooth O i.val).symm
    (complexFibreChartAreaInverse_aemeasurable C σ hSmooth O P A i)
    (complexFibreChartAreaPushforward_le_global C σ hSmooth P A i) f

theorem complexFibreScalarAreaChartPullback_norm_le (i : P.frames)
    (f : Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)) :
    ‖complexFibreScalarAreaChartPullback C σ hSmooth P A i f‖ ≤ ‖f‖ :=
  l2DominatedPullbackCLM_norm_le
    (complexFibreChartAreaMeasure C σ hSmooth O P A i)
    (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
    (complexFibreLineFrameChart C σ hSmooth O i.val).symm
    (complexFibreChartAreaInverse_aemeasurable C σ hSmooth O P A i)
    (complexFibreChartAreaPushforward_le_global C σ hSmooth P A i) f

/-- The direct localization of every genuine smooth scalar uses its
original pointwise value in the original inverse chart. -/
theorem complexFibreScalarAreaChartPullback_ofSmooth_ae (i : P.frames)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarAreaChartPullback C σ hSmooth P A i
        (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f) =ᵐ[
          complexFibreChartAreaMeasure C σ hSmooth O P A i]
      f.val ∘ (complexFibreLineFrameChart C σ hSmooth O i.val).symm :=
  (complexFibreScalarAreaChartPullback_ae C σ hSmooth P A i _).trans
    (complexFibreScalarAreaChart_ae_of_ae C σ hSmooth P A i
      (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A f))

end ArithCoh.Archimedean
