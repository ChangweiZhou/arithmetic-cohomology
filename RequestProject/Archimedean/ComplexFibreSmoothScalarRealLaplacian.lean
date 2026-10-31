module

public import RequestProject.Archimedean.ChartRealLaplacian
public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The actual smooth scalar Laplacian commutes with real projection

Real projection is constructed on the original global smooth scalar carrier.
Its commutation with the actual smooth action follows from the proved
Hessian-trace chart formula and the real-valued geometric area density.
The integral statement uses the same original global area measure.

The imported smooth-domain proof retains the explicit publication hold on
`ComplexFibreGlobalChartTestDecomposition`; this file does not discharge it.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothScalarRealPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance smoothScalarRealPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance smoothScalarRealPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- Pointwise real projection remains in the original global smooth carrier. -/
def complexFibreSmoothScalarRealPart
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarSubmodule C σ hSmooth := by
  letI := complexFibreChartedSpace C σ hSmooth
  refine ⟨fun p => scalarRealProjection (f.val p), ?_⟩
  intro p
  have hf := (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mp (f.property p)
  refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mpr
      ⟨scalarRealProjection.continuous.continuousAt.comp hf.1, ?_⟩
  have hF : ContDiffWithinAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth f.val p)
      (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p) := hf.2
  exact scalarRealProjection.contDiff.comp_contDiffWithinAt hF

@[simp] theorem complexFibreSmoothScalarRealPart_apply
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (p : ComplexRationalPoint C σ) :
    (complexFibreSmoothScalarRealPart C σ hSmooth f).val p = (f.val p).re := rfl

/-- Reality is pointwise, on the original geometric points. -/
theorem complexFibreSmoothScalarRealPart_im
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (p : ComplexRationalPoint C σ) :
    ((complexFibreSmoothScalarRealPart C σ hSmooth f).val p).im = 0 := by
  simp only [complexFibreSmoothScalarRealPart_apply, Complex.ofReal_im]

theorem complexFibreSmoothScalarRealPart_eq_self
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0) :
    complexFibreSmoothScalarRealPart C σ hSmooth f = f := by
  apply Subtype.ext
  funext p
  apply Complex.ext
  · rfl
  · simpa only [complexFibreSmoothScalarRealPart_apply, Complex.ofReal_im] using (hf p).symm

/-- Equality of actual chart functions determines an original scalar. -/
theorem complexFibreSmoothScalar_ext_in_frame_charts
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hfg : ∀ (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ),
      z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target →
      complexFibreScalarInChart C σ hSmooth f.val i.center z =
        complexFibreScalarInChart C σ hSmooth g.val i.center z) : f = g := by
  apply Subtype.ext
  funext p
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  have hp : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have h := hfg i (φ p) (φ.map_source hp)
  change f.val (φ.symm (φ p)) = g.val (φ.symm (φ p)) at h
  simpa only [φ.left_inv hp] using h

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- Reality preservation is derived from the actual every-chart Hessian trace
and the actual real area density, rather than assumed for an abstract operator. -/
theorem complexFibreSmoothScalarLaplacian_realPart
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarLaplacian C σ hSmooth A
        (complexFibreSmoothScalarRealPart C σ hSmooth f) =
      complexFibreSmoothScalarRealPart C σ hSmooth
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f) := by
  apply complexFibreSmoothScalar_ext_in_frame_charts C σ hSmooth
  intro i z hz
  change complexFibreScalarInChart C σ hSmooth
      (complexFibreSmoothScalarLaplacian C σ hSmooth A
        (complexFibreSmoothScalarRealPart C σ hSmooth f)).val i.center z =
    scalarRealProjection (complexFibreScalarInChart C σ hSmooth
      (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val i.center z)
  rw [complexFibreSmoothScalarLaplacian_in_chart C σ hSmooth A _ i z hz,
    complexFibreSmoothScalarLaplacian_in_chart C σ hSmooth A f i z hz]
  let F := complexFibreScalarInChart C σ hSmooth f.val i.center
  have hF : ContDiffAt ℝ 2 F z :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth f.val i.center z
      f.property hz.1).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  change -(4 * (A.weight i z : ℂ))⁻¹ *
      localEuclideanLaplacian (scalarRealProjection ∘ F) z =
    scalarRealProjection (-(4 * (A.weight i z : ℂ))⁻¹ * localEuclideanLaplacian F z)
  rw [localEuclideanLaplacian_comp_clm scalarRealProjection hF]
  have hc : ((-(4 * A.weight i z)⁻¹ : ℝ) : ℂ) =
      -(4 * (A.weight i z : ℂ))⁻¹ := by push_cast; rfl
  rw [← hc, scalarRealProjection_ofReal_mul]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A

/-- The real projection commutes with the original area integral. -/
theorem complexFibreSmoothScalarRealPart_integral
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, (complexFibreSmoothScalarRealPart C σ hSmooth f).val p ∂μ) =
      scalarRealProjection (∫ p, f.val p ∂μ) := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  have hf : Integrable f.val μ :=
    (complexFibreSmoothScalar_memLp C σ hSmooth P A f).integrable
      (by norm_num : (1 : ENNReal) ≤ 2)
  exact scalarRealProjection.integral_comp_comm hf

/-- A normalized original smooth solution stays normalized after real
projection. No probability-area premise is needed. -/
theorem complexFibreSmoothScalarRealPart_integral_zero
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : (∫ p, f.val p ∂μ) = 0) :
    (∫ p, (complexFibreSmoothScalarRealPart C σ hSmooth f).val p ∂μ) = 0 := by
  rw [complexFibreSmoothScalarRealPart_integral C σ hSmooth A P f, hf, map_zero]

end ArithCoh.Archimedean
