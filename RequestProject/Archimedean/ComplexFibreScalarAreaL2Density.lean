module

public import RequestProject.Archimedean.ComplexFibreScalarAreaL2
public import RequestProject.Archimedean.ComplexFibreSmoothPartitions
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Genuine density of global smooth scalars in the actual area L2 space

Smooth approximation on the existing real smooth compact Hausdorff manifold
proves sup-norm density in continuous functions. The finite Borel area measure
is weakly regular because the actual manifold is metrizable. Continuous-map
Lp density then gives density of the original scalar a.e.-class map in the
whole `Lp ℂ 2 μ[P,A]`, rather than only in a newly defined smooth closure.
The geometric partition `P` and area density `A` remain arbitrary and explicit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology ContDiff Manifold

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance : CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance : T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

/-- Forget smoothness while retaining the literal global scalar function. -/
def complexFibreSmoothScalarToContinuousMap :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℂ] C(ComplexRationalPoint C σ, ℂ) where
  toFun f := ⟨f.val, complexFibreSmoothScalar_continuous C σ hSmooth f⟩
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl

/-- Genuine uniform approximation by the original smooth scalar functions. -/
theorem complexFibreSmoothScalarToContinuousMap_denseRange :
    DenseRange (complexFibreSmoothScalarToContinuousMap C σ hSmooth) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := complexFibre_isRealSmoothManifold C σ hSmooth
  apply Metric.denseRange_iff.mpr
  intro F ε hε
  obtain ⟨g, hg, _⟩ := F.continuous.exists_contMDiff_approx
    (modelWithCornersSelf ℝ ℂ) ⊤ (ε := fun _ => ε) continuous_const (fun _ => hε)
  refine ⟨⟨g, g.contMDiff⟩, ?_⟩
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro p
  change dist (F p) (g p) < ε
  rw [dist_comm]
  exact hg p

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local instance : IsFiniteMeasure (complexFibreGlobalAreaMeasure C σ hSmooth O P A) :=
  complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A

/-- The existing `MemLp.toLp` map is exactly Mathlib's continuous-map Lp
inclusion on the same literal scalar representative. -/
theorem complexFibreSmoothScalarToAreaL2_eq_continuousToLp
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f =
      ContinuousMap.toLp 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) ℂ
        (complexFibreSmoothScalarToContinuousMap C σ hSmooth f) := by
  apply Lp.ext
  exact (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A f).trans
    ((complexFibreSmoothScalarToContinuousMap C σ hSmooth f).coeFn_toLp
      (p := 2) (𝕜 := ℂ) (complexFibreGlobalAreaMeasure C σ hSmooth O P A)).symm

/-- The original global smooth scalar classes are dense in the entire actual
scalar L2 space. No density premise or smooth-closure target is introduced. -/
theorem complexFibreSmoothScalarToAreaL2_denseRange :
    DenseRange (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := complexFibre_isRealSmoothManifold C σ hSmooth
  letI := Manifold.metrizableSpace (modelWithCornersSelf ℝ ℂ) (ComplexRationalPoint C σ)
  have hd := (ContinuousMap.toLp_denseRange ℂ
    (complexFibreGlobalAreaMeasure C σ hSmooth O P A) ℂ (p := 2) ENNReal.ofNat_ne_top).comp
    (complexFibreSmoothScalarToContinuousMap_denseRange C σ hSmooth)
    (ContinuousMap.toLp 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) ℂ).continuous
  apply hd.mono
  rintro y ⟨f, rfl⟩
  exact ⟨f, complexFibreSmoothScalarToAreaL2_eq_continuousToLp C σ hSmooth P A f⟩

/-- The actual unit-line core isometry also has dense range in the entire
scalar L2 space, by the already proved algebraic scalar/unit equivalence. -/
theorem complexFibreUnitEnergyScalarAreaL2Isometry_denseRange :
    DenseRange (complexFibreUnitEnergyScalarAreaL2Isometry C σ hSmooth P A) := by
  apply (complexFibreSmoothScalarToAreaL2_denseRange C σ hSmooth P A).mono
  rintro y ⟨f, rfl⟩
  refine ⟨(complexFibreLineEnergySectionEquiv C σ hSmooth O P A
    (complexFibreCanonicalUnitMetric C σ hSmooth)).symm
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f), ?_⟩
  change complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
    ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm
      (complexFibreLineEnergySectionEquiv C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth)
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A
          (complexFibreCanonicalUnitMetric C σ hSmooth)).symm
            (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

end ArithCoh.Archimedean
