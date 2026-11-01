module

public import RequestProject.Archimedean.ComplexFibreSmoothAreaDensity
public import RequestProject.Archimedean.ComplexFibreFrameCoordinateDerivatives

/-!
# Extending chart densities from a covering sub-atlas

Line metrics (`ComplexFibreSmoothLineCoefficientMetric`) and area densities
(`ComplexFibreSmoothAreaDensity`) on X_σ are families of positive smooth chart functions over
*all* frame-chart indices of a line `M`, related on overlaps by a multiplicative chart cocycle
`κ` (`|g_ij|⁻²` for metrics, `|T'_ij|²` for area densities). Such a family is determined by
its values on any covering sub-atlas: given a choice `s p` of an index whose chart source
contains `p`, for every point `p`, and weights `w p` on the charts `s p` satisfying the law
among themselves, `extWeight` extends them to all indices (`extWeight_eq`, `extWeight_smooth`,
`extWeight_pos`, `extWeight_law`, `extWeight_sub`) and the extension is unique
(`extWeight_unique`).

This is used in `ForwardDeligneSerreDualMetric` to put on `L' = ω ⊗ L⁻¹` the area density `A`
and the dual metric `(A H)⁻¹`, which are explicit only on the gauge-fixed frames of `L'`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped ContDiff Topology

namespace ArithCoh.Jorgenson.DeligneSerreDual

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (M : C.X.Modules)

local instance serreDualExtensionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local notation "χ" => complexFibreLineFrameChart C σ hSmooth M
local notation "Idx" => ComplexFibreLineFrameChartIndex C σ M
/-- The chart transition between two frame charts of `M`. -/
abbrev chartTr (i j : ComplexFibreLineFrameChartIndex C σ M) :
    OpenPartialHomeomorph ℂ ℂ :=
  (complexFibreLineFrameChart C σ hSmooth M i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth M j)

local notation "TT" => chartTr C σ hSmooth M

/-- A positive smooth multiplicative cocycle on the chart overlaps of `M`. -/
structure ChartCocycle where
  κ : Idx → Idx → ℂ → ℝ
  smooth : ∀ i j, ContDiffOn ℝ ∞ (κ i j) (TT i j).source
  pos : ∀ i j z, z ∈ (TT i j).source → 0 < κ i j z
  cocycle : ∀ i j k z, z ∈ (TT i j).source → (χ i).symm z ∈ (χ k).source →
    κ i k z = κ i j z * κ j k ((TT i j) z)

variable {C σ hSmooth M}

theorem trans_apply' (i j : Idx) (z : ℂ) : (TT i j) z = χ j ((χ i).symm z) := rfl

theorem trans_symm_apply_of_mem {i j : Idx} {z : ℂ} (hz : z ∈ (TT i j).source) :
    (χ j).symm ((TT i j) z) = (χ i).symm z := (χ j).left_inv hz.2

theorem trans_mem_target {i j : Idx} {z : ℂ} (hz : z ∈ (TT i j).source) :
    (TT i j) z ∈ (χ j).target := (χ j).map_source hz.2

theorem ChartCocycle.self (κ : ChartCocycle C σ hSmooth M) (i : Idx) {z : ℂ}
    (hz : z ∈ (χ i).target) : κ.κ i i z = 1 := by
  have hzz : z ∈ (TT i i).source := ⟨hz, (χ i).map_target hz⟩
  have h := κ.cocycle i i i z hzz ((χ i).map_target hz)
  have hT : (TT i i) z = z := (χ i).right_inv hz
  rw [hT] at h
  have hp := κ.pos i i z hzz
  have : κ.κ i i z * (κ.κ i i z - 1) = 0 := by linarith [h]
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hp.ne'
  · linarith

/-- Covering sub-atlas data: an index `s p` at each point, and weights on these charts
satisfying the cocycle law among themselves. -/
structure SubAtlasWeights (κ : ChartCocycle C σ hSmooth M) where
  s : ComplexRationalPoint C σ → Idx
  mem : ∀ p, p ∈ (χ (s p)).source
  w : ComplexRationalPoint C σ → ℂ → ℝ
  smooth : ∀ p, ContDiffOn ℝ ∞ (w p) (χ (s p)).target
  pos : ∀ p z, z ∈ (χ (s p)).target → 0 < w p z
  law : ∀ p q z, z ∈ (TT (s p) (s q)).source → w p z = κ.κ (s p) (s q) z * w q ((TT (s p) (s q)) z)

variable {κ : ChartCocycle C σ hSmooth M} (D : SubAtlasWeights κ)

/-- The extension of the sub-atlas weights to an arbitrary index. -/
def extWeight (i : Idx) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ (χ i).target then
    κ.κ i (D.s ((χ i).symm z)) z * D.w ((χ i).symm z) ((TT i (D.s ((χ i).symm z))) z) else 0

/-- **Any** covering index of the sub-atlas computes the extension. -/
theorem extWeight_eq (i : Idx) {z : ℂ} (hz : z ∈ (χ i).target) (q : ComplexRationalPoint C σ)
    (hq : (χ i).symm z ∈ (χ (D.s q)).source) :
    extWeight D i z = κ.κ i (D.s q) z * D.w q ((TT i (D.s q)) z) := by
  classical
  set p := (χ i).symm z with hp
  have hzp : z ∈ (TT i (D.s p)).source := ⟨hz, D.mem p⟩
  unfold extWeight
  rw [if_pos hz]
  have hy : (TT i (D.s p)) z ∈ (TT (D.s p) (D.s q)).source := by
    refine ⟨trans_mem_target hzp, ?_⟩
    show (χ (D.s p)).symm ((TT i (D.s p)) z) ∈ (χ (D.s q)).source
    rw [trans_symm_apply_of_mem hzp]
    exact hq
  have hlaw := D.law p q _ hy
  have hTT : (TT (D.s p) (D.s q)) ((TT i (D.s p)) z) = (TT i (D.s q)) z := by
    rw [trans_apply' (D.s p) (D.s q), trans_symm_apply_of_mem hzp]
    rfl
  rw [hTT] at hlaw
  rw [hlaw, κ.cocycle i (D.s p) (D.s q) z hzp hq]
  ring

theorem extWeight_pos (i : Idx) {z : ℂ} (hz : z ∈ (χ i).target) : 0 < extWeight D i z := by
  set p := (χ i).symm z
  have hzp : z ∈ (TT i (D.s p)).source := ⟨hz, D.mem p⟩
  rw [extWeight_eq D i hz p (D.mem p)]
  exact mul_pos (κ.pos _ _ _ hzp) (D.pos p _ (trans_mem_target hzp))

theorem extWeight_smooth (i : Idx) : ContDiffOn ℝ ∞ (extWeight D i) (χ i).target := by
  apply contDiffOn_of_locally_contDiffOn
  intro z₀ hz₀
  set q := (χ i).symm z₀
  refine ⟨(TT i (D.s q)).source, (TT i (D.s q)).open_source, ⟨hz₀, D.mem q⟩, ?_⟩
  have hT : ContDiffOn ℝ ∞ (TT i (D.s q)) (TT i (D.s q)).source :=
    ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth M i (D.s q)
      ).contDiffOn_of_completeSpace).restrict_scalars ℝ
  have hmap : Set.MapsTo (TT i (D.s q)) (TT i (D.s q)).source (χ (D.s q)).target :=
    fun z hz => trans_mem_target hz
  have h := (κ.smooth i (D.s q)).mul ((D.smooth q).comp hT hmap)
  refine (h.mono Set.inter_subset_right).congr ?_
  intro z hz
  exact extWeight_eq D i hz.1 q hz.2.2

/-- **The cocycle law for the extension.** -/
theorem extWeight_law (i j : Idx) {z : ℂ} (hz : z ∈ (TT i j).source) :
    extWeight D i z = κ.κ i j z * extWeight D j ((TT i j) z) := by
  set q := (χ i).symm z
  have hq : (χ i).symm z ∈ (χ (D.s q)).source := D.mem q
  have hzq : z ∈ (TT i (D.s q)).source := ⟨hz.1, hq⟩
  have hsym := trans_symm_apply_of_mem hz
  have hq' : (χ j).symm ((TT i j) z) ∈ (χ (D.s q)).source := by rw [hsym]; exact hq
  rw [extWeight_eq D i hz.1 q hq, extWeight_eq D j (trans_mem_target hz) q hq']
  have hTT : (TT j (D.s q)) ((TT i j) z) = (TT i (D.s q)) z := by
    rw [trans_apply' j (D.s q), hsym]
    rfl
  rw [hTT, κ.cocycle i j (D.s q) z hz hq]
  ring

/-- The extension restricts to the given weights on the sub-atlas. -/
theorem extWeight_sub (p : ComplexRationalPoint C σ) {z : ℂ} (hz : z ∈ (χ (D.s p)).target) :
    extWeight D (D.s p) z = D.w p z := by
  rw [extWeight_eq D (D.s p) hz p ((χ (D.s p)).map_target hz), κ.self _ hz]
  rw [show (TT (D.s p) (D.s p)) z = z from (χ (D.s p)).right_inv hz, one_mul]

/-- **Uniqueness.** Any family satisfying the law and restricting to the sub-atlas weights
is the extension on every chart target. -/
theorem extWeight_unique (V : Idx → ℂ → ℝ)
    (hlaw : ∀ i j z, z ∈ (TT i j).source → V i z = κ.κ i j z * V j ((TT i j) z))
    (hsub : ∀ p z, z ∈ (χ (D.s p)).target → V (D.s p) z = D.w p z)
    (i : Idx) {z : ℂ} (hz : z ∈ (χ i).target) : V i z = extWeight D i z := by
  set q := (χ i).symm z
  have hzq : z ∈ (TT i (D.s q)).source := ⟨hz, D.mem q⟩
  rw [hlaw i (D.s q) z hzq, hsub q _ (trans_mem_target hzq), extWeight_eq D i hz q (D.mem q)]

/-! ### The two cocycles -/

variable (C σ hSmooth M)

/-- The metric cocycle `|g_ij|⁻²`. -/
def metricCocycle : ChartCocycle C σ hSmooth M where
  κ i j z := (Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth M i j z))⁻¹
  smooth i j := complexFibreLineFrameCoefficient_inv_normSq_smooth C σ hSmooth M i j
  pos i j z hz := inv_pos.mpr (Complex.normSq_pos.mpr
    (complexFibreLineFrameCoefficient_ne_zero C σ hSmooth M i j z hz))
  cocycle i j k z hz hk := by
    have h := complexFibreLineFrameCoefficient_comp_transport C σ hSmooth M i j k z hz hk
    rw [← h, Complex.normSq_mul, mul_inv]

/-- The area cocycle `|T'_ij|²`. -/
def areaCocycle : ChartCocycle C σ hSmooth M where
  κ i j z := Complex.normSq (deriv (TT i j) z)
  smooth i j := complexFibreFrameTransition_normSq_deriv_smooth C σ hSmooth M i j
  pos i j z hz := Complex.normSq_pos.mpr (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth M
    i j hz)
  cocycle i j k z hz hk := by
    rw [complexFibreFrameTransition_deriv_cocycle C σ hSmooth M i j k hz
      ⟨hz.1, hk⟩, Complex.normSq_mul, mul_comm]

variable {C σ hSmooth M}

/-- The metric law in the form of `ComplexFibreSmoothLineCoefficientMetric`. -/
theorem metricCocycle_eq (i j : Idx) {z : ℂ} (hz : z ∈ (TT i j).source) :
    (metricCocycle C σ hSmooth M).κ i j z =
      Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth M j i ((TT i j) z)) := by
  have h := complexFibreLineFrameCoefficient_mul_reverse_transport C σ hSmooth M i j z hz
  have h' := congrArg Complex.normSq h
  rw [Complex.normSq_mul, map_one] at h'
  change (Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth M i j z))⁻¹ = _
  rw [inv_eq_of_mul_eq_one_right h']

/-- **The extended line metric.** -/
def extMetric (D : SubAtlasWeights (metricCocycle C σ hSmooth M)) :
    ComplexFibreSmoothLineCoefficientMetric C σ hSmooth M where
  weight := extWeight D
  smooth := extWeight_smooth D
  positive i _ hz := extWeight_pos D i hz
  transition i j z hz := by
    rw [extWeight_law D i j hz, metricCocycle_eq i j hz]

/-- **The extended area density.** -/
def extArea (D : SubAtlasWeights (areaCocycle C σ hSmooth M)) :
    ComplexFibreSmoothAreaDensity C σ hSmooth M where
  weight := extWeight D
  smooth := extWeight_smooth D
  positive i _ hz := extWeight_pos D i hz
  transition i j _ hz := extWeight_law D i j hz

/-- A metric agrees with the extension of its own sub-atlas values. -/
theorem metric_weight_eq_ext (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth M)
    (D : SubAtlasWeights (metricCocycle C σ hSmooth M))
    (hsub : ∀ p z, z ∈ (χ (D.s p)).target → H.weight (D.s p) z = D.w p z)
    (i : Idx) {z : ℂ} (hz : z ∈ (χ i).target) : H.weight i z = (extMetric D).weight i z :=
  extWeight_unique D H.weight (fun i j y hy => by
    rw [H.transition i j y hy, metricCocycle_eq i j hy]) hsub i hz

/-- An area density agrees with the extension of its own sub-atlas values. -/
theorem area_weight_eq_ext (A : ComplexFibreSmoothAreaDensity C σ hSmooth M)
    (D : SubAtlasWeights (areaCocycle C σ hSmooth M))
    (hsub : ∀ p z, z ∈ (χ (D.s p)).target → A.weight (D.s p) z = D.w p z)
    (i : Idx) {z : ℂ} (hz : z ∈ (χ i).target) : A.weight i z = (extArea D).weight i z :=
  extWeight_unique D A.weight (fun i j y hy => A.transition i j y hy) hsub i hz

end ArithCoh.Jorgenson.DeligneSerreDual
