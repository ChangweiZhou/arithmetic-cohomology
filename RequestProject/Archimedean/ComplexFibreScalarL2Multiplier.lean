module

public import RequestProject.Archimedean.ComplexFibreScalarAreaL2Equivalence
public import RequestProject.Archimedean.ChartL2CompactMultiplier
public import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Literal smooth scalar multiplication on the actual area L2 space and
its transport through the proved canonical-unit isometry. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology ContDiff ENNReal Manifold
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarL2MultiplierPointTopology : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance scalarL2MultiplierPointMeasurable : MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance scalarL2MultiplierPointBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- Pointwise multiplication preserves the original smooth scalar carrier. -/
def complexFibreSmoothScalarMul
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarSubmodule C σ hSmooth := by
  letI := complexFibreChartedSpace C σ hSmooth
  refine ⟨fun p => f.val p * g.val p, ?_⟩
  intro p
  have hf := (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mp (f.property p)
  have hg := (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mp (g.property p)
  refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨hf.1.mul hg.1, ?_⟩
  have hF : ContDiffWithinAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth f.val p)
      (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p) := hf.2
  have hG : ContDiffWithinAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth g.val p)
      (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p) := hg.2
  exact hF.mul hG

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "E" => complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A
local notation "L" => ComplexFibreLineL2 C σ hSmooth O P A H

/-- Compactness of the genuine curve supplies the bounded multiplier. -/
theorem complexFibreSmoothScalar_memLp_top
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) : MemLp f.val ∞ μ := by
  letI := complexRationalPoint_compactSpace C σ
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  exact (complexFibreSmoothScalar_continuous C σ hSmooth f).memLp_of_hasCompactSupport
    (isClosed_tsupport f.val).isCompact

/-- Actual pointwise multiplication of scalar area L2 classes. -/
def complexFibreScalarAreaL2Multiplier
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2
    ((complexFibreSmoothScalar_memLp_top C σ hSmooth P A f).toLp f.val)

theorem complexFibreScalarAreaL2Multiplier_ae
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (u : Lp ℂ 2 μ) :
    complexFibreScalarAreaL2Multiplier C σ hSmooth P A f u =ᵐ[μ]
      fun p => f.val p * u p := by
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((complexFibreSmoothScalar_memLp_top C σ hSmooth P A f).toLp f.val) u
  filter_upwards [hh, (complexFibreSmoothScalar_memLp_top C σ hSmooth P A f).coeFn_toLp]
    with p hp hf
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2
    ((complexFibreSmoothScalar_memLp_top C σ hSmooth P A f).toLp f.val) u) p = _
  rw [hp, hf]
  rfl

/-- Multiplication agrees with the original pointwise smooth product. -/
theorem complexFibreScalarAreaL2Multiplier_smooth
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarAreaL2Multiplier C σ hSmooth P A f
      (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A g) =
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
      (complexFibreSmoothScalarMul C σ hSmooth f g) := by
  apply Lp.ext
  filter_upwards [complexFibreScalarAreaL2Multiplier_ae C σ hSmooth P A f
      (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A g),
    complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A g,
    complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A
      (complexFibreSmoothScalarMul C σ hSmooth f g)] with p hp hg hfg
  rw [hp, hg, hfg]
  rfl

/-- Transport to the original canonical-unit completion, with no closed
energy-graph multiplier assumed or introduced. -/
def complexFibreUnitLineL2ScalarMultiplier
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) : L →L[ℂ] L :=
  (E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((complexFibreScalarAreaL2Multiplier C σ hSmooth P A f).comp
      (E).toContinuousLinearEquiv.toContinuousLinearMap)

theorem complexFibreUnitLineL2ScalarMultiplier_area
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (u : L) :
    E (complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A f u) =
      complexFibreScalarAreaL2Multiplier C σ hSmooth P A f (E u) := by
  change E ((E).symm _) = _
  exact (E).apply_symm_apply _

/-- The multiplier's scalar realization is literally the product a.e. -/
theorem complexFibreUnitLineL2ScalarMultiplier_area_ae
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (u : L) :
    E (complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A f u) =ᵐ[μ]
      fun p => f.val p * E u p := by
  rw [complexFibreUnitLineL2ScalarMultiplier_area]
  exact complexFibreScalarAreaL2Multiplier_ae C σ hSmooth P A f (E u)

theorem complexFibreUnitLineL2ScalarMultiplier_smooth
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A f
      (complexFibreLineL2Embedding C σ hSmooth O P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
          (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g))) =
      complexFibreLineL2Embedding C σ hSmooth O P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
          (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
            (complexFibreSmoothScalarMul C σ hSmooth f g))) := by
  apply (E).injective
  rw [complexFibreUnitLineL2ScalarMultiplier_area,
    complexFibreUnitLineScalarAreaL2Equiv_scalar,
    complexFibreUnitLineScalarAreaL2Equiv_scalar,
    complexFibreScalarAreaL2Multiplier_smooth]

end ArithCoh.Archimedean
end
