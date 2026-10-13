module

public import RequestProject.Archimedean.ChartScalarRealProjection
public import RequestProject.Archimedean.ComplexFibreScalarUnitCore

/-! Original smooth scalar real projection, isolated from closed-operator estimates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance pointwiseRealScalarTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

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

/-- The original smooth real-part projection as a REAL-linear operator,
not incorrectly as a complex-linear operator. -/
def complexFibreSmoothScalarRealProjectionLinear :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℝ]
      complexFibreSmoothScalarSubmodule C σ hSmooth where
  toFun := complexFibreSmoothScalarRealPart C σ hSmooth
  map_add' f g := by
    apply Subtype.ext
    funext p
    change (((f.val p + g.val p).re : ℝ) : ℂ) =
      ((f.val p).re : ℂ) + ((g.val p).re : ℂ)
    rw [Complex.add_re, Complex.ofReal_add]
  map_smul' r f := by
    apply Subtype.ext
    funext p
    change ((((r : ℝ) • f.val p).re : ℝ) : ℂ) =
      (r : ℝ) • ((f.val p).re : ℂ)
    simp [Complex.real_smul, Complex.mul_re]

end ArithCoh.Archimedean
