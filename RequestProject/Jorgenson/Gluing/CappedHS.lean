module

public import RequestProject.Jorgenson.Gluing.CappedHSDiag
public import RequestProject.Jorgenson.Gluing.GateMatchedFibre

/-!
# The matched capped base: two-circle form, `P(t)` Hilbert–Schmidt, Krein trace identity (T2)

On the matched capped base (`matchedCappedBaseMetric … L`, cap radius `δ = capRadius L`) the
metric is the convex cap `capProfile' δ` on `|z| ≤ ¼` of each marked disk, hence exactly the flat
cylinder `|z|⁻²` on `√2 δ ≤ |z| ≤ ¼` (`capProfile'_cylinder`), the same region on which it agrees
with the flat-neck fibre (`flatFibreMetric_neck_weight_eq_matchedCappedBaseMetric_first`). So for
`√2 δ < r₀ < ¼`:

* `matchedCollar₁/₂`: flat collars `[√2 δ, ¼]` of the spin data in the two marked charts;
* `matchedCappedCut`: the cut along `|z| = r₀` in both marked disks (charts with disjoint
  sources), `matchedCappedTwoCircleClosedForm` its AtlasPort Krein form;
* **`matchedCapped_isHilbertSchmidt_P`**: the Poisson operator `P(t)` is Hilbert–Schmidt;
* **`matchedCapped_trace_identity`**: `G_t − G_{D,t}`, `R′(t)` nuclear and
  `Tr(G_t − G_{D,t}) = Tr(R(t)⁻¹ R′(t))`.

Both are unconditional (no hypothesis beyond `√2 δ < r₀ < ¼`).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedHS

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (P : SpinAtlas S) (L : ℝ)

/-- The spin area density of the matched capped base. -/
abbrev matchedCappedSpinArea : ComplexFibreSmoothAreaDensity (spinLineAtlas P) :=
  spinAnalyticArea P (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L)

/-- The spin line metric of the matched capped base. -/
abbrev matchedCappedSpinMetric : ComplexFibreSmoothLineCoefficientMetric (spinLineAtlas P) :=
  spinAnalyticMetric P (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L)

theorem spinFrameMetric_of_cyl {g : AtlasMetric S.chart} {i : S.ι} {z : ℂ}
    (h : g.weight i z = (‖z‖ ^ 2)⁻¹) (hz : 0 < ‖z‖) : spinFrameMetric g i z = ‖z‖ := by
  rw [spinFrameMetric, h, Real.sqrt_inv, Real.sqrt_sq hz.le, one_div, inv_inv]

theorem sqrt_two_mul_sq (δ : ℝ) : (Real.sqrt 2 * δ) ^ 2 = 2 * δ ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]

theorem matched_flat_aux {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : Real.sqrt 2 * δ ≤ ‖z‖) :
    2 * δ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sqrt_two_mul_sq]
  exact pow_le_pow_left₀ (by positivity) hz 2

variable (hδ : Real.sqrt 2 * capRadius L < 1 / 4)

/-- **The flat collar `[√2 δ, ¼]` of the first marked chart.** -/
def matchedCollar₁ :
    FlatCollar (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) where
  j := e₁
  lo := Real.sqrt 2 * capRadius L
  hi := 1 / 4
  lo_pos := mul_pos (Real.sqrt_pos.2 (by norm_num)) (capRadius_pos L)
  lt := hδ
  sub := fun z hz => marked_first_disk B S e₁ he₁
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hz.2])
  area := fun z hz => by
    change (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z = _
    rw [matchedCappedBaseMetric_weight_first_inner B S hcharts A e₁ e₂ he₁ he₂ L hz.2]
    exact capProfile'_cylinder (capRadius_pos L) (matched_flat_aux (capRadius_pos L) hz.1)
  metric := fun z hz => by
    change spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₁ z = _
    refine spinFrameMetric_of_cyl S ?_ ((mul_pos (Real.sqrt_pos.2 (by norm_num))
      (capRadius_pos L)).trans_le hz.1)
    rw [matchedCappedBaseMetric_weight_first_inner B S hcharts A e₁ e₂ he₁ he₂ L hz.2]
    exact capProfile'_cylinder (capRadius_pos L) (matched_flat_aux (capRadius_pos L) hz.1)

/-- **The flat collar `[√2 δ, ¼]` of the second marked chart.** -/
def matchedCollar₂ :
    FlatCollar (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) where
  j := e₂
  lo := Real.sqrt 2 * capRadius L
  hi := 1 / 4
  lo_pos := mul_pos (Real.sqrt_pos.2 (by norm_num)) (capRadius_pos L)
  lt := hδ
  sub := fun z hz => marked_second_disk B S e₂ he₂
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hz.2])
  area := fun z hz => by
    change (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z = _
    rw [matchedCappedBaseMetric_weight_second_inner B S hcharts A e₁ e₂ he₁ he₂ L hz.2]
    exact capProfile'_cylinder (capRadius_pos L) (matched_flat_aux (capRadius_pos L) hz.1)
  metric := fun z hz => by
    change spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₂ z = _
    refine spinFrameMetric_of_cyl S ?_ ((mul_pos (Real.sqrt_pos.2 (by norm_num))
      (capRadius_pos L)).trans_le hz.1)
    rw [matchedCappedBaseMetric_weight_second_inner B S hcharts A e₁ e₂ he₁ he₂ L hz.2]
    exact capProfile'_cylinder (capRadius_pos L) (matched_flat_aux (capRadius_pos L) hz.1)

variable {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4)

/-- **The two-circle cut of the matched capped base**: `|z| = r₀` in both marked disks. -/
def matchedCappedCut :
    FlatTwoChartCut (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) where
  C₁ := matchedCollar₁ B S hcharts A e₁ e₂ he₁ he₂ P L (h₁.trans h₂)
  C₂ := matchedCollar₂ B S hcharts A e₁ e₂ he₁ he₂ P L (h₁.trans h₂)
  r₁ := r₀
  r₂ := r₀
  lo₁ := h₁
  hi₁ := h₂
  lo₂ := h₁
  hi₂ := h₂
  le₁ := by change (1 / 4 : ℝ) ≤ 1; norm_num
  le₂ := by change (1 / 4 : ℝ) ≤ 1; norm_num
  disj := marked_disjoint B S e₁ e₂ he₁ he₂

variable (Pt : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- **The two-circle Krein form of the matched capped base** (cut `|z| = r₀` in both marked
disks, spin data of `matchedCappedBaseMetric … L`). -/
abbrev matchedCappedTwoCircleClosedForm :=
  (matchedCappedCut B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂).form Pt

/-- **T2: `P(t)` is Hilbert–Schmidt on the matched capped base** (unconditionally). -/
theorem matchedCapped_isHilbertSchmidt_P {t : ℝ} (ht : 0 < t) :
    IsHilbertSchmidt
      ((matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ Pt).P t) :=
  (matchedCappedCut B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂).isHilbertSchmidt_P Pt ht

/-- **T2: Krein trace identity on the matched capped base** (unconditionally):
`G_t − G_{D,t}` and `R′(t)` are nuclear and `Tr(G_t − G_{D,t}) = Tr(R(t)⁻¹ R′(t))`. -/
theorem matchedCapped_trace_identity {t : ℝ} (ht : 0 < t) :
    let F := matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ Pt
    IsNuclear ((F.toFormData t ht).resolvent - (F.toFormData t ht).dirichletResolvent) ∧
      IsNuclear (deriv F.R t) ∧
      trace ((F.toFormData t ht).resolvent - (F.toFormData t ht).dirichletResolvent) =
        trace ((F.toFormData t ht).dtnInv ∘L deriv F.R t) :=
  (matchedCappedCut B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂).trace_identity Pt ht

/-- **T2 (diagonal form)**: the diagonal sum of `R(t) − R(s)` in the two-circle basis is finite. -/
theorem matchedCapped_diag_sum_ne_top {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∑' k, ENNReal.ofReal
      ⟪((matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ Pt).R t -
          (matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ Pt).R s)
        (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≠ ⊤ :=
  (matchedCappedCut B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂).diag_sum_ne_top Pt hs hst

end ArithCoh.Jorgenson.Gluing.CappedHS
