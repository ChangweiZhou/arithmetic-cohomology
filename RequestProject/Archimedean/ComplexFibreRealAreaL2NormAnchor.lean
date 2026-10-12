module

public import RequestProject.Archimedean.ComplexFibreRealDiskAreaAnchor
public import RequestProject.Archimedean.ComplexFibreSmoothScalarGreenIdentity

set_option autoImplicit false

/-!
# Original real scalar area mass bounded by its literal scalar-area L² norm

This uses the proved identity of the smooth scalar L² inner product with
the original Borel area integral, and the elementary pointwise inequality
(Re z)^2 ≤ normSq z. It is the missing bridge from the local density
lower bound to the input coordinate of the actual Hilbert graph.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance scalarRealAreaNormTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance scalarRealAreaNormMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance scalarRealAreaNormBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩


/-- The original smooth scalar area-L² squared norm is the integral
of the literal complex squared modulus, for the actual area measure. -/
theorem complexFibreSmoothScalar_areaL2_norm_sq_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 =
      ∫ p, Complex.normSq (f.val p) ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
  have hf : Continuous f.val :=
    complexFibreSmoothScalar_continuous C σ hSmooth f
  have hInt : Integrable (fun p : ComplexRationalPoint C σ =>
      star (f.val p) * f.val p) (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
      (fun p => star (f.val p) * f.val p) (hf.star.mul hf)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),
    complexFibreSmoothScalarToAreaL2_inner,
    complexFibreIntegratedLinePairing_global_scalar]
  rw [← integral_re hInt]
  apply integral_congr_ae
  filter_upwards [] with p
  have he := congrArg Complex.re
    (Complex.normSq_eq_conj_mul_self (z := f.val p))
  simpa only [Complex.ofReal_re, Complex.star_def] using he.symm

/-- The actual squared real scalar has no more global L² mass than
the original complex scalar, without postulating real-L² contraction. -/
theorem complexFibreSmoothScalar_realSq_integral_le_areaL2_norm_sq
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, (f.val p).re ^ 2 ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) ≤
      ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 := by
  have hNormCont : Continuous (fun p : ComplexRationalPoint C σ =>
      Complex.normSq (f.val p)) :=
    Complex.continuous_normSq.comp
      (complexFibreSmoothScalar_continuous C σ hSmooth f)
  have hNormInt : Integrable (fun p : ComplexRationalPoint C σ =>
      Complex.normSq (f.val p)) (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
    have hc : Continuous (fun p : ComplexRationalPoint C σ =>
        ((Complex.normSq (f.val p) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp hNormCont
    simpa only [Complex.ofReal_re] using
      (complexFibreGlobalAreaMeasure_integrable C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
        (fun p => ((Complex.normSq (f.val p) : ℝ) : ℂ)) hc).re
  have hRealInt :=
    complexFibreSmoothScalar_realSq_global_integrable C σ hSmooth P A f
  have hle : ∀ p : ComplexRationalPoint C σ,
      (f.val p).re ^ 2 ≤ Complex.normSq (f.val p) := by
    intro p
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (f.val p).im]
  calc
    (∫ p, (f.val p).re ^ 2 ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) ≤
        ∫ p, Complex.normSq (f.val p) ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
      integral_mono hRealInt hNormInt hle
    _ = _ := (complexFibreSmoothScalar_areaL2_norm_sq_integral
      C σ hSmooth P A f).symm

/-- The radial-average anchor's local weight is obtained from genuine
compact chart geometry, and the resulting unweighted original disk real
mass is bounded by the actual scalar-area L² norm squared. -/
theorem complexFibreSmoothScalar_realSq_closedDisk_le_areaL2
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ∃ c : ℝ, 0 < c ∧
      c * (∫ z in Metric.closedBall (0 : ℂ) (Real.exp b),
        (f.val ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z)).re ^ 2) ≤
      ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 := by
  obtain ⟨c, hc, hDisk⟩ :=
    complexFibreSmoothScalar_realSq_closedDisk_area_anchor
      C σ hSmooth P A f j b hBj
  exact ⟨c, hc,
    hDisk.trans (complexFibreSmoothScalar_realSq_integral_le_areaL2_norm_sq
      C σ hSmooth P A f)⟩

end ArithCoh.Archimedean
end
