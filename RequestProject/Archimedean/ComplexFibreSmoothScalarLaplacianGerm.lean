module

public import RequestProject.Archimedean.ChartCutoffLogClassicalLaplacian
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealLaplacian
public import RequestProject.Archimedean.ComplexFibreNormalizedGreenPotential

/-!
# Locality and reality of the actual original smooth Faltings action

These are consequences of its proved literal Hessian-trace chart formula.
No new operator, distributional premise, or smooth-domain assumption occurs.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance scalarLaplacianGermPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ


/-- Pull back an actual original-point germ into any chart containing that point. -/
theorem complexFibreScalarInChart_eventuallyEq_of_germ
    (f g : ComplexRationalPoint C σ → ℂ)
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (x : ComplexRationalPoint C σ)
    (hx : x ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).source)
    (h : f =ᶠ[𝓝 x] g) :
    complexFibreScalarInChart C σ hSmooth f i.center =ᶠ[
      𝓝 ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i) x)]
      complexFibreScalarInChart C σ hSmooth g i.center := by
  let φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  have hc : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    simpa only [φ.left_inv hx] using
      (φ.symm.continuousAt (φ.map_source hx)).tendsto
  exact h.comp_tendsto hc

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
include A

/-- The original smooth action is local at the actual geometric point. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_congr_germ
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (x : ComplexRationalPoint C σ) (h : f.val =ᶠ[𝓝 x] g.val) :
    ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) f).val x = ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) g).val x := by
  let i := complexFibreCanonicalUnitFrameChart C σ x
  let φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  have hx : x ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  have hf := complexFibreSmoothScalarFaltingsLaplacian_in_chart
    C σ hSmooth A f i (φ x) (φ.map_source hx)
  have hg := complexFibreSmoothScalarFaltingsLaplacian_in_chart
    C σ hSmooth A g i (φ x) (φ.map_source hx)
  change ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) f).val (φ.symm (φ x)) = _ at hf
  change ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) g).val (φ.symm (φ x)) = _ at hg
  rw [φ.left_inv hx] at hf hg
  rw [hf, hg, chartClassical_laplacian_congr
    (complexFibreScalarInChart_eventuallyEq_of_germ C σ hSmooth f.val g.val i x hx h)]

/-- Constants disappear from the actual Hessian trace. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_sub_constant
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (c : ℂ) :
    (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) (f - complexFibreSmoothScalarConstant C σ hSmooth c) = (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) f := by
  apply complexFibreSmoothScalar_ext_in_frame_charts C σ hSmooth
  intro i z hz
  rw [complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A
    (f - complexFibreSmoothScalarConstant C σ hSmooth c) i z hz,
    complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A f i z hz]
  congr 1
  change localEuclideanLaplacian
    (fun w => complexFibreScalarInChart C σ hSmooth f.val i.center w - c) z = _
  apply chartClassical_laplacian_sub_const
  exact (complexFibreScalarInChart_contDiffAt C σ hSmooth f.val i.center z
    f.property hz.1).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)

/-- The original smooth action of a literal constant vanishes. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_constant (c : ℂ) :
    (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) (complexFibreSmoothScalarConstant C σ hSmooth c) = 0 := by
  apply complexFibreSmoothScalar_ext_in_frame_charts C σ hSmooth
  intro i z hz
  rw [complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A
    (complexFibreSmoothScalarConstant C σ hSmooth c) i z hz]
  change _ * localEuclideanLaplacian (fun _ : ℂ => c) z = 0
  rw [chartClassical_laplacian_const, mul_zero]

/-- Addition is proved for the genuine smooth action in its original carrier. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_add
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) (f + g) = (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) f + (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) g := by
  apply complexFibreSmoothScalar_ext_in_frame_charts C σ hSmooth
  intro i z hz
  change complexFibreScalarInChart C σ hSmooth ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) (f + g)).val i.center z =
    complexFibreScalarInChart C σ hSmooth ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) f).val i.center z +
    complexFibreScalarInChart C σ hSmooth ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) g).val i.center z
  rw [complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A (f + g) i z hz,
    complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A f i z hz,
    complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A g i z hz]
  have hf : ContDiffAt ℝ 2 (complexFibreScalarInChart C σ hSmooth f.val i.center) z :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth f.val i.center z
      f.property hz.1).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hg : ContDiffAt ℝ 2 (complexFibreScalarInChart C σ hSmooth g.val i.center) z :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth g.val i.center z
      g.property hz.1).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  change _ * localEuclideanLaplacian
    (fun w => complexFibreScalarInChart C σ hSmooth f.val i.center w +
      complexFibreScalarInChart C σ hSmooth g.val i.center w) z = _
  rw [chartClassical_laplacian_add hf hg, mul_add]

/-- The actual Faltings action preserves pointwise real-valuedness. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_im
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ x, (f.val x).im = 0) (x : ComplexRationalPoint C σ) :
    (((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) f).val x).im = 0 := by
  have h := complexFibreSmoothScalarLaplacian_realPart C σ hSmooth A f
  rw [complexFibreSmoothScalarRealPart_eq_self C σ hSmooth f hf] at h
  have hL : ((complexFibreSmoothScalarLaplacian C σ hSmooth A f).val x).im = 0 := by
    rw [h]
    exact complexFibreSmoothScalarRealPart_im C σ hSmooth _ x
  have hc : (2 / (Real.pi : ℂ)) = ((2 / Real.pi : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  change ((2 / (Real.pi : ℂ)) *
    (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val x).im = 0
  rw [hc, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, hL, mul_zero]

end ArithCoh.Archimedean
