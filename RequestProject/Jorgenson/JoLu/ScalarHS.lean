module

public import RequestProject.Jorgenson.JoLu.ScalarHSBounds
public import RequestProject.Jorgenson.JoLu.ScalarAssembly

/-!
# R3b: the Poisson operators of the four scalar Krein forms are Hilbert–Schmidt

Instantiation of the twist-generic layer (`ScalarHSChart`, `ScalarHSSection`, `ScalarHSBounds`)
at **twist `0`** (`TwCollar 0`: `Ar = |z|⁻²`, `Hm = |z|⁰ = 1`, the scalar unit metric).

* `TwSameChartCut`: two flat collars of twist `τ₀` in the **same** chart, separated
  (`C₁.hi < C₂.lo`); `toCut` its `TwoCircleCut`, `isHilbertSchmidt_P`. The cross vanishing of the
  per-circle bound comes from `traceGraph_chartTest`: a chart test supported in the open collar
  of one circle has zero Fourier coefficients on the other circle.
* the flat neck `{4|τ| ≤ |z| ≤ ¼}` of the scalar fibre data (`flatScalarArea`,
  `plumbingUnitMetric`) and the cylinders `{√2 δ ≤ |z| ≤ ¼}` of the matched capped scalar base
  data (`matchedScalarArea`, `baseUnitMetric`) are twist-`0` flat collars;
* **`scalarFibreForm_poissonHS`**, **`scalarCappedForm_poissonHS`**: `PoissonHS` for the forms of
  `ScalarForms`, unconditionally;
* `scalarCutData_hHSf₁ … _hHSc₀` and `ScalarKreinCore.ofCutData`: the R3b fields of
  `ScalarKreinCore` discharged.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions ENNReal Manifold
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarHS

/-! ### Two flat collars in the same chart -/

section SameChart

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
variable {τ₀ : ℝ} {Ar : ComplexFibreSmoothAreaDensity 𝔛}
  {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}

/-- **Two cut circles with separated flat collars in the same chart.** -/
structure TwSameChartCut (τ₀ : ℝ) (Ar : ComplexFibreSmoothAreaDensity 𝔛)
    (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛) where
  C₁ : TwCollar τ₀ Ar Hm
  C₂ : TwCollar τ₀ Ar Hm
  r₁ : ℝ
  r₂ : ℝ
  lo₁ : C₁.lo < r₁
  hi₁ : r₁ < C₁.hi
  lo₂ : C₂.lo < r₂
  hi₂ : r₂ < C₂.hi
  le₁ : C₁.hi ≤ 1
  le₂ : C₂.hi ≤ 1
  same : C₂.j = C₁.j
  sep : C₁.hi < C₂.lo

variable (D : TwSameChartCut τ₀ Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)

namespace TwSameChartCut

/-- The two-circle cut along `|z| = r₁` (collar `C₁`) and `|z| = r₂` (collar `C₂`). -/
def toCut : TwoCircleCut 𝔛 where
  c₁ := D.C₁.circle D.r₁ D.lo₁ D.hi₁
  c₂ := D.C₂.circle D.r₂ D.lo₂ D.hi₂
  same_chart := D.same
  sep := D.sep

/-- **The closed form of the cut.** -/
abbrev form := twoCircleClosedForm Pt Ar Hm D.toCut

/-- A chart test supported in the open collar `{lo < |z| < hi}` has zero trace on a circle of the
same chart outside `[lo, hi]`. -/
theorem traceGraph_chartTest_eq_zero (c' : NeckCircle 𝔛) {j : 𝔛.ι} (h : c'.j = j) {lo hi : ℝ}
    (hr : c'.r₀ ∉ Icc lo hi) (U : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ))
    (hU : tsupport U ⊆ openAnnRegion lo hi) :
    traceGraph c' Pt Ar Hm (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm j U) = 0 := by
  ext m
  rw [traceGraph_chartTest Pt Ar Hm c' h]
  have h0 : (fun θ => U (cyl (Real.log c'.r₀) θ)) = fun _ => 0 := by
    funext θ
    refine image_eq_zero_of_notMem_tsupport fun hz => hr ?_
    have := hU hz
    rw [openAnnRegion, mem_inter_iff, mem_setOf_eq, mem_setOf_eq, norm_cyl,
      Real.exp_log c'.r₀_pos] at this
    exact ⟨this.1.le, this.2.le⟩
  rw [circleCoeff, h0, fourierCoeffOn_zero_fun, mul_zero]
  rfl

theorem form_γ_fst (u) : twoComp 0 ((D.form Pt).γ u) =
    neckTraceReal (D.C₁.circle D.r₁ D.lo₁ D.hi₁) Pt Ar Hm u := by
  rw [twoComp_zero]; rfl

theorem form_γ_snd (u) : twoComp 1 ((D.form Pt).γ u) =
    neckTraceReal (D.C₂.circle D.r₂ D.lo₂ D.hi₂) Pt Ar Hm u := by
  rw [twoComp_one]; rfl

theorem form_γ_snd_test (U : 𝓓(complexFibreLineFrameTarget 𝔛 D.C₁.j, ℂ))
    (hU : tsupport U ⊆ openAnnRegion D.C₁.lo D.C₁.hi) :
    twoComp 1 ((D.form Pt).γ
      (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm D.C₁.j U))) = 0 := by
  rw [form_γ_snd, neckTraceReal, Realify.map_apply, Realify.down_up,
    traceGraph_chartTest_eq_zero Pt (D.C₂.circle D.r₂ D.lo₂ D.hi₂) D.same
      (fun h => by
        have := h.2
        change D.r₂ ≤ D.C₁.hi at this
        linarith [D.lo₂, D.sep]) U hU]
  rfl

theorem form_γ_fst_test (U : 𝓓(complexFibreLineFrameTarget 𝔛 D.C₂.j, ℂ))
    (hU : tsupport U ⊆ openAnnRegion D.C₂.lo D.C₂.hi) :
    twoComp 0 ((D.form Pt).γ
      (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm D.C₂.j U))) = 0 := by
  rw [form_γ_fst, neckTraceReal, Realify.map_apply, Realify.down_up,
    traceGraph_chartTest_eq_zero Pt (D.C₁.circle D.r₁ D.lo₁ D.hi₁) D.same.symm
      (fun h => by
        have := h.1
        change D.C₂.lo ≤ D.r₁ at this
        linarith [D.hi₁, D.sep]) U hU]
  rfl

/-- **Diagonal entries of `R(t) − R(s)` are `O(w⁻²)`**, uniformly. -/
theorem diag_entry_le {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ K : ℝ, ∀ k : TwoIdx,
      ⟪((D.form Pt).R t - (D.form Pt).R s) (twoVec k), twoVec k⟫_ℝ ≤
        K / traceWeight ((k.2.1 : ℝ) + τ₀) ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := tw_circle_diag_entry_le Pt D.C₁ D.le₁ D.lo₁ D.hi₁ _
    (twoTrace_surjective Pt Ar Hm D.toCut) 0 (D.form_γ_fst Pt)
    (fun j hj U hU => by
      have : j = 1 := by fin_cases j <;> simp_all
      subst this; exact D.form_γ_snd_test Pt U hU) hs hst
  obtain ⟨K₂, hK₂, h₂⟩ := tw_circle_diag_entry_le Pt D.C₂ D.le₂ D.lo₂ D.hi₂ _
    (twoTrace_surjective Pt Ar Hm D.toCut) 1 (D.form_γ_snd Pt)
    (fun j hj U hU => by
      have : j = 0 := by fin_cases j <;> simp_all
      subst this; exact D.form_γ_fst_test Pt U hU) hs hst
  refine ⟨K₁ + K₂, ?_⟩
  rintro ⟨i, n, r⟩
  have hw := pow_pos (traceWeight_pos ((n : ℝ) + τ₀)) 2
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact (h₁ n r).trans (div_le_div_of_nonneg_right (by linarith) hw.le)
  · exact (h₂ n r).trans (div_le_div_of_nonneg_right (by linarith) hw.le)

/-- **The diagonal sum is finite.** -/
theorem diag_sum_ne_top {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∑' k, ENNReal.ofReal
      ⟪((D.form Pt).R t - (D.form Pt).R s) (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≠ ⊤ := by
  obtain ⟨K, hK⟩ := D.diag_entry_le Pt hs hst
  refine ne_top_of_le_ne_top
    (b := ∑' k : TwoIdx, ENNReal.ofReal (K / traceWeight ((k.2.1 : ℝ) + τ₀) ^ 2)) ?_
    (ENNReal.tsum_le_tsum fun k => by
      rw [twoCircleBasis_apply]; exact ENNReal.ofReal_le_ofReal (hK k))
  rw [tsum_twoIdx (fun n => ENNReal.ofReal (K / traceWeight ((n : ℝ) + τ₀) ^ 2))]
  exact ENNReal.mul_ne_top (by simp) (tsum_annulus_bound_ne_top D.C₁.τ_nonneg D.C₁.τ_le K)

/-- **`P(t)` is Hilbert–Schmidt.** -/
theorem isHilbertSchmidt_P {t : ℝ} (ht : 0 < t) : IsHilbertSchmidt ((D.form Pt).P t) :=
  (D.form Pt).isHilbertSchmidt_P_of_diag (half_pos ht) (half_lt_self ht) twoCircleBasis
    (D.diag_sum_ne_top Pt (half_pos ht) (half_lt_self ht))

end TwSameChartCut

end SameChart

open ArithCoh.Archimedean ArithCoh.Jorgenson.Gluing
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarForms

/-! ### The flat-neck scalar fibre -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- The scalar fibre area is `|z|⁻²` on the neck collar `{4|τ| ≤ |z| ≤ ¼}`. -/
theorem flatScalarArea_collar {z : ℂ} (h₁ : 4 * ‖τ.value‖ ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1 / 4) :
    (flatScalarArea B τ S hcharts hfirst hsecond A).weight (Sum.inr ()) z = (‖z‖ ^ 2)⁻¹ := by
  have hz := (collar_central τ h₁ h₂).1
  change Real.exp (1 * (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).chart (Sum.inr ()) z) *
    neckDensity τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩) z = _
  rw [flatNeckWeightScalar_chart, one_mul,
    exp_flatNeckLogRatio_mul τ _ _ hz
      (baseMetric_marked_pos A hfirst B.first_disk z (neck_mem_ball hz))
      (baseMetric_marked_pos A hsecond B.second_disk _ (neck_mem_ball (neckSwap_mem τ hz))),
    collar_flatNeckDensity τ _ _ h₁ h₂]

/-- **The scalar neck collar** `[lo, hi] ⊆ [4|τ|, ¼]`: a flat collar of twist `0`. -/
def neckCollar (lo hi : ℝ) (h₁ : 4 * ‖τ.value‖ ≤ lo) (hlt : lo < hi) (h₂ : hi ≤ 1 / 4) :
    TwCollar 0 (flatScalarArea B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric B τ S hcharts hfirst hsecond A) where
  j := Sum.inr ()
  lo := lo
  hi := hi
  lo_pos := by have := norm_pos_iff.mpr τ.nonzero; linarith
  lt := hlt
  sub := by
    rw [NeckTrace.plumbingLineAtlas_neck_target]
    intro z hz
    exact NeckTrace.annulus_subset_neck τ (r₂ := 1 / 4) (by norm_num)
      ⟨h₁.trans hz.1, hz.2.trans h₂⟩
  area := fun z hz => flatScalarArea_collar B τ S hcharts hfirst hsecond A (h₁.trans hz.1)
    (hz.2.trans h₂)
  metric := fun z _ => by rw [mul_zero, Real.rpow_zero]; rfl
  τ_nonneg := le_rfl
  τ_le := zero_le_one

variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

/-- The scalar fibre cut as two separated twist-`0` collars of the neck chart. -/
def fibreSameChartCut :
    TwSameChartCut 0 (flatScalarArea B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric B τ S hcharts hfirst hsecond A) where
  C₁ := neckCollar B τ S hcharts hfirst hsecond A (4 * ‖τ.value‖) (ρ₁ + (ρ₂ - ρ₁) / 3) le_rfl
    (by linarith) (by linarith)
  C₂ := neckCollar B τ S hcharts hfirst hsecond A (ρ₂ - (ρ₂ - ρ₁) / 3) (1 / 4) (by linarith)
    (by linarith) le_rfl
  r₁ := ρ₁
  r₂ := ρ₂
  lo₁ := h₁
  hi₁ := by change ρ₁ < ρ₁ + (ρ₂ - ρ₁) / 3; linarith
  lo₂ := by change ρ₂ - (ρ₂ - ρ₁) / 3 < ρ₂; linarith
  hi₂ := h₂
  le₁ := by change ρ₁ + (ρ₂ - ρ₁) / 3 ≤ 1; linarith
  le₂ := by change (1 / 4 : ℝ) ≤ 1; norm_num
  same := rfl
  sep := by change ρ₁ + (ρ₂ - ρ₁) / 3 < ρ₂ - (ρ₂ - ρ₁) / 3; linarith

/-- **R3b on the flat-neck fibre**: the Poisson operator of `scalarFibreForm` is
Hilbert–Schmidt for every `t > 0`. -/
theorem scalarFibreForm_poissonHS :
    PoissonHS (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) := fun _ ht =>
  (fibreSameChartCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).isHilbertSchmidt_P
    (plumbingPartition B τ S hcharts hfirst hsecond A) ht

end Fibre

/-! ### The matched capped scalar base -/

section Capped

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)

theorem matchedScalarArea_first {z : ℂ} (h₁ : Real.sqrt 2 * capRadius L ≤ ‖z‖)
    (h₂ : ‖z‖ ≤ 1 / 4) :
    (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z = (‖z‖ ^ 2)⁻¹ := by
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  change Real.exp (1 * (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₁ z) *
    A.weight ⟨S.chart e₁, hcharts e₁⟩ z = _
  rw [matchedCappedBaseWeightScalar_chart_first, one_mul,
    exp_matchedCapChartFn_mul _ (capRadius_pos L) hz
      (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁) z hz),
    DirichletCancel.matchedCappedDensity_inner _ _ h₂]
  exact capProfile'_cylinder (capRadius_pos L) (matched_flat_aux (capRadius_pos L) h₁)

theorem matchedScalarArea_second {z : ℂ} (h₁ : Real.sqrt 2 * capRadius L ≤ ‖z‖)
    (h₂ : ‖z‖ ≤ 1 / 4) :
    (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z = (‖z‖ ^ 2)⁻¹ := by
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  change Real.exp (1 * (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₂ z) *
    A.weight ⟨S.chart e₂, hcharts e₂⟩ z = _
  rw [matchedCappedBaseWeightScalar_chart_second, one_mul,
    exp_matchedCapChartFn_mul _ (capRadius_pos L) hz
      (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂) z hz),
    DirichletCancel.matchedCappedDensity_inner _ _ h₂]
  exact capProfile'_cylinder (capRadius_pos L) (matched_flat_aux (capRadius_pos L) h₁)

variable (hδ : Real.sqrt 2 * capRadius L < 1 / 4)

/-- **The scalar cylinder `[√2 δ, ¼]` of the first marked chart**: a flat collar of twist `0`. -/
def scalarCollar₁ :
    TwCollar 0 (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)
      (CitedInputs.baseUnitMetric S hcharts A) where
  j := e₁
  lo := Real.sqrt 2 * capRadius L
  hi := 1 / 4
  lo_pos := sqrt_two_capRadius_pos L
  lt := hδ
  sub := fun z hz => marked_first_disk B S e₁ he₁
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hz.2])
  area := fun z hz => matchedScalarArea_first B S hcharts A e₁ e₂ he₁ he₂ L hz.1 hz.2
  metric := fun z _ => by rw [mul_zero, Real.rpow_zero]; rfl
  τ_nonneg := le_rfl
  τ_le := zero_le_one

/-- **The scalar cylinder `[√2 δ, ¼]` of the second marked chart**. -/
def scalarCollar₂ :
    TwCollar 0 (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)
      (CitedInputs.baseUnitMetric S hcharts A) where
  j := e₂
  lo := Real.sqrt 2 * capRadius L
  hi := 1 / 4
  lo_pos := sqrt_two_capRadius_pos L
  lt := hδ
  sub := fun z hz => marked_second_disk B S e₂ he₂
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hz.2])
  area := fun z hz => matchedScalarArea_second B S hcharts A e₁ e₂ he₁ he₂ L hz.1 hz.2
  metric := fun z _ => by rw [mul_zero, Real.rpow_zero]; rfl
  τ_nonneg := le_rfl
  τ_le := zero_le_one

variable {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4)

/-- The scalar capped cut as two twist-`0` collars in the disjoint marked charts. -/
def cappedTwoChartCut :
    TwTwoChartCut 0 (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)
      (CitedInputs.baseUnitMetric S hcharts A) where
  C₁ := scalarCollar₁ B S hcharts A e₁ e₂ he₁ he₂ L (h₁.trans h₂)
  C₂ := scalarCollar₂ B S hcharts A e₁ e₂ he₁ he₂ L (h₁.trans h₂)
  r₁ := r₀
  r₂ := r₀
  lo₁ := h₁
  hi₁ := h₂
  lo₂ := h₁
  hi₂ := h₂
  le₁ := by change (1 / 4 : ℝ) ≤ 1; norm_num
  le₂ := by change (1 / 4 : ℝ) ≤ 1; norm_num
  disj := marked_disjoint B S e₁ e₂ he₁ he₂

/-- **R3b on the matched capped base**: the Poisson operator of `scalarCappedForm` is
Hilbert–Schmidt for every `t > 0`. -/
theorem scalarCappedForm_poissonHS :
    PoissonHS (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) := fun _ ht =>
  (cappedTwoChartCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂).isHilbertSchmidt_P
    (CitedInputs.basePartition S hcharts A) ht

end Capped

/-! ### The R3b fields of `ScalarKreinCore` -/

section Core

open ArithCoh.Jorgenson.JoLu.ScalarAssembly ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Degeneration.GeometricPair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} (D : ScalarCutData p)

theorem scalarCutData_hHSf₁ : ∀ m, PoissonHS (D.F₁ m) := fun _ =>
  scalarFibreForm_poissonHS _ _ _ _ _ _ _ _ _ _

theorem scalarCutData_hHSf₀ : ∀ m, PoissonHS (D.F₀ m) := fun _ =>
  scalarFibreForm_poissonHS _ _ _ _ _ _ _ _ _ _

theorem scalarCutData_hHSc₁ : ∀ m, PoissonHS (D.C₁ m) := fun _ =>
  scalarCappedForm_poissonHS _ _ _ _ _ _ _ _ _ _ _

theorem scalarCutData_hHSc₀ : ∀ m, PoissonHS (D.C₀ m) := fun _ =>
  scalarCappedForm_poissonHS _ _ _ _ _ _ _ _ _ _ _

/-- **`ScalarKreinCore` with R3b discharged**: only R3c (`hδ`) and the R3e split remain. -/
def ScalarKreinCore.ofCutData
    (hδ : ∀ m lam (hlam : 0 < lam) (T₁ : KreinSpectralInputs (D.F₁ m) lam hlam)
      (T₀ : KreinSpectralInputs (D.F₀ m) lam hlam)
      (T₁' : KreinSpectralInputs (D.C₁ m) lam hlam)
      (T₀' : KreinSpectralInputs (D.C₀ m) lam hlam),
      ∀ t, 0 < t → spectralTrace T₁.m t - spectralTrace T₀.m t - spectralTrace T₁'.m t +
        spectralTrace T₀'.m t = 0)
    (Ψ χ : ℕ → ℝ → ℝ)
    (hsplit : ∀ m, ∀ lam ∈ Ioi (0 : ℝ), D.Φ m lam = Ψ m lam + χ m lam)
    (hΨi : ∀ m, IntegrableOn (Ψ m) (Ioi 0)) (hχi : ∀ m, IntegrableOn (χ m) (Ioi 0))
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Ψ m lam| ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Ψ m lam) atTop (𝓝 0)) :
    ScalarKreinCore p where
  toScalarCutData := D
  hHSf₁ := scalarCutData_hHSf₁ D
  hHSf₀ := scalarCutData_hHSf₀ D
  hHSc₁ := scalarCutData_hHSc₁ D
  hHSc₀ := scalarCutData_hHSc₀ D
  hδ := hδ
  Ψ := Ψ
  χ := χ
  hsplit := hsplit
  hΨi := hΨi
  hχi := hχi
  g := g
  hg := hg
  hbound := hbound
  hlim := hlim

end Core

end ArithCoh.Jorgenson.JoLu.ScalarHS
