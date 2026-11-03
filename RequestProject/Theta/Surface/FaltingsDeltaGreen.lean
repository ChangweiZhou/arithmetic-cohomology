module

public import RequestProject.Faltings.Elliptic.FibreGreenChartLaplacian
public import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen
public import RequestProject.Archimedean.ComplexFibreArakelovAreaDensityFinite
public import RequestProject.Archimedean.ComplexFibreSmoothScalarDolbeault
public import RequestProject.Archimedean.ChartCutoffLogClassicalLaplacian
public import RequestProject.Archimedean.ComplexFibreGreenReciprocity

/-!
# D04 cut, step (2), Green factor: the chart Laplacian of `log G(·, q)` on the partition atlas

The charts of the partition atlas `S = complexFibrePartitionHolAtlas P` are the frame charts
(`S.chart k = φ k.val` by definition, and `complexFibreScalarInChart f k.center = f ∘ (φ k).symm`
by `rfl`), so the M14 result `faltingsElliptic_fibrePotential_chart_laplacian` applies verbatim.

* **`laplacian_log_multiplicativeGreen_partition`**: for `φ_k⁻¹ z ≠ q`,
  `Δ_w log G_q(φ_k⁻¹ w)|_{w=z} = −2π A_k(z) / V` (Mathlib's `Δ`, `V = μ_A(X)`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry NumberField Filter InnerProductSpace
open ArithCoh.Curves
open scoped Topology ContDiff Laplacian

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance faltingsDeltaGreenTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsDeltaGreenT2 : T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- **The Green factor**: `Δ_w log G_q(φ_k⁻¹ w) = −2π A_k(w) / V` off the pole. -/
theorem laplacian_log_multiplicativeGreen_partition (q : ComplexRationalPoint C σ)
    (k : P.frames) {z : ℂ}
    (hz : z ∈ ((complexFibrePartitionHolAtlas C σ hSmooth P).chart k).target)
    (hzq : ((complexFibrePartitionHolAtlas C σ hSmooth P).chart k).symm z ≠ q) :
    Δ (fun w => Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q
        (((complexFibrePartitionHolAtlas C σ hSmooth P).chart k).symm w))) z =
      -(2 * Real.pi * A.weight k.val z /
        ArithCoh.Faltings.Elliptic.faltingsEllipticFibreArea C σ hSmooth P A) := by
  set φk := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k.val
  have hchart : (complexFibrePartitionHolAtlas C σ hSmooth P).chart k = φk := rfl
  rw [hchart] at hz hzq ⊢
  set x := φk.symm z
  obtain ⟨s, hs⟩ := complexFibreNormalizedLogPotential_exists_smooth_germ C σ hSmooth P A
    hConnected q x hzq
  set f : ℂ → ℂ := complexFibreScalarInChart C σ hSmooth s.val k.val.center
  have hf : ContDiffAt ℝ ∞ f z :=
    complexFibreScalarInChart_contDiffAt C σ hSmooth s.val k.val.center z s.property hz.1
  have hc : Tendsto φk.symm (𝓝 z) (𝓝 x) := (φk.symm.continuousAt hz).tendsto
  have hne : ∀ᶠ w in 𝓝 z, φk.symm w ≠ q :=
    hc.eventually (isClosed_singleton.isOpen_compl.mem_nhds hzq)
  have hgerm : ∀ᶠ w in 𝓝 z, complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q
      (φk.symm w) = s.val (φk.symm w) := hs.comp_tendsto hc
  have hev : (fun w => Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q
      (φk.symm w))) =ᶠ[𝓝 z] fun w => (-(Complex.reCLM : ℂ →L[ℝ] ℝ)) (f w) := by
    filter_upwards [hne, hgerm] with w hw hw'
    rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q _ hw,
      Real.log_exp, hw']
    rfl
  rw [(laplacian_congr_nhds hev).self_of_nhds]
  have hl := (hf.of_le (by norm_cast)).laplacian_CLM_comp_left
    (l := -(Complex.reCLM : ℂ →L[ℝ] ℝ))
  rw [show (fun w => (-(Complex.reCLM : ℂ →L[ℝ] ℝ)) (f w)) =
      (-(Complex.reCLM : ℂ →L[ℝ] ℝ)) ∘ f from rfl, hl]
  have hpot : f =ᶠ[𝓝 z] complexFibreScalarInChart C σ hSmooth
      (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q) k.val.center := by
    filter_upwards [hgerm] with w hw
    exact hw.symm
  have hΔ := ArithCoh.Faltings.Elliptic.faltingsElliptic_fibrePotential_chart_laplacian C σ
    hSmooth P A hConnected q k.val z hz hzq
  rw [← chartClassical_laplacian_congr hpot, chartClassical_laplacian_eq_mathlib] at hΔ
  rw [Function.comp_apply, hΔ]
  simp only [ContinuousLinearMap.neg_apply, Complex.reCLM_apply]
  rw [show (2 * (Real.pi : ℂ) * (A.weight k.val z : ℂ) /
      (ArithCoh.Faltings.Elliptic.faltingsEllipticFibreArea C σ hSmooth P A : ℂ)) =
      ((2 * Real.pi * A.weight k.val z /
        ArithCoh.Faltings.Elliptic.faltingsEllipticFibreArea C σ hSmooth P A : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_re]

/-- **The Green factor in the pole variable** (by reciprocity `G(p, q) = G(q, p)`):
`Δ_w log G_{φ_k⁻¹ w}(q) = −2π A_k(w) / V` off `q`. -/
theorem laplacian_log_multiplicativeGreen_partition_pole (q : ComplexRationalPoint C σ)
    (k : P.frames) {z : ℂ}
    (hz : z ∈ ((complexFibrePartitionHolAtlas C σ hSmooth P).chart k).target)
    (hzq : ((complexFibrePartitionHolAtlas C σ hSmooth P).chart k).symm z ≠ q) :
    Δ (fun w => Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
        (((complexFibrePartitionHolAtlas C σ hSmooth P).chart k).symm w) q)) z =
      -(2 * Real.pi * A.weight k.val z /
        ArithCoh.Faltings.Elliptic.faltingsEllipticFibreArea C σ hSmooth P A) := by
  simp_rw [complexFibreMultiplicativeGreen_reciprocity C σ hSmooth P A hConnected _ q]
  exact laplacian_log_multiplicativeGreen_partition C σ hSmooth P A hConnected q k hz hzq

end ArithCoh.Archimedean
