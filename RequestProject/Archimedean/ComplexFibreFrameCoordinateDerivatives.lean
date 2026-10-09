module

public import RequestProject.Archimedean.ComplexFibreLineFrameCharts
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Actual frame-coordinate derivative cocycles

Analyticity is already proved for the curve's chart transitions. Their literal
inverse and composition laws now imply the derivative cocycle, inverse-product
identity, and nonvanishing. These are the coordinate factors needed for area
densities and global patch measure comparisons.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frameCoordinateDerivativesPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem complexFibreFrameTransition_hasDerivAt
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    HasDerivAt
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j))
      (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) z :=
  ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j) z hz).differentiableAt.hasDerivAt

theorem complexFibreFrameTransition_deriv_self
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L i)) z = 1 := by
  let φ := complexFibreLineFrameChart C σ hSmooth L i
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ φ.target := φ.open_target.mem_nhds hz
  have heq : (φ.symm.trans φ : ℂ → ℂ) =ᶠ[𝓝 z] id :=
    hmem.mono (fun w hw => φ.right_inv hw)
  exact ((hasDerivAt_id z).congr_of_eventuallyEq heq).deriv

theorem complexFibreFrameTransition_deriv_cocycle
    (i j k : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hij : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source)
    (hik : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L k)).source) :
    deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L k)) z =
      deriv ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L k))
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) *
      deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let T := fun a b => (φ a).symm.trans (φ b)
  have hpj : (φ i).symm z ∈ (φ j).source := hij.2
  have hpk : (φ i).symm z ∈ (φ k).source := hik.2
  have hjk : T i j z ∈ (T j k).source := by
    refine ⟨(φ j).map_source hpj, ?_⟩
    change (φ j).symm ((φ j) ((φ i).symm z)) ∈ (φ k).source
    rw [(φ j).left_inv hpj]
    exact hpk
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ (T i j).source ∩ (T i k).source :=
    ((T i j).open_source.inter (T i k).open_source).mem_nhds ⟨hij, hik⟩
  have heq : (T i k : ℂ → ℂ) =ᶠ[𝓝 z] (T j k ∘ T i j) := by
    filter_upwards [hmem] with w hw
    have hpjw : (φ i).symm w ∈ (φ j).source := hw.1.2
    change (φ k) ((φ i).symm w) = (φ k) ((φ j).symm ((φ j) ((φ i).symm w)))
    rw [(φ j).left_inv hpjw]
  have hd := (complexFibreFrameTransition_hasDerivAt C σ hSmooth L j k hjk).comp z
    (complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j hij)
  exact (hd.congr_of_eventuallyEq heq).deriv

theorem complexFibreFrameTransition_deriv_inverse_product
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    deriv ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L i))
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) *
      deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z = 1 := by
  have h := complexFibreFrameTransition_deriv_cocycle C σ hSmooth L i j i hz
    ⟨hz.1, (complexFibreLineFrameChart C σ hSmooth L i).map_target hz.1⟩
  rw [complexFibreFrameTransition_deriv_self C σ hSmooth L i hz.1] at h
  exact h.symm

theorem complexFibreFrameTransition_deriv_ne_zero
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) z ≠ 0 := by
  intro hzero
  have h := complexFibreFrameTransition_deriv_inverse_product C σ hSmooth L i j hz
  rw [hzero, mul_zero] at h
  exact zero_ne_one h

end ArithCoh.Archimedean
