module

public import RequestProject.Jorgenson.Gluing.CappedSplitRestr
public import RequestProject.Jorgenson.Gluing.DirichletConcreteNS

/-!
# Capped splittings, part 5: the matched capped base and `hδ` (T5, capped side)

On the matched capped base (`matchedCappedBaseMetric … L`, metric `capProfile' δ` on
`|z| ≤ ¼` of both marked disks, `δ = capRadius L`):

* `matchedCappedCut₂`: the flat two-chart cut along `|z| = r₁` in the first and `|z| = r₂` in the
  second marked disk (`√2 δ < rᵢ < ¼`; the cut of `matchedCappedCut` has `r₁ = r₂ = r₀`, the cut
  matching the NS fibre with cut radii `ρ₁ < ρ₂` has `r₁ = ρ₂`, `r₂ = |τ|/ρ₁`);
* `matchedCapCut`: its `CapCut` structure with the matched weights `matchedWq L`, `matchedWm L`
  (`spinFrameMetric = (capProfile' δ)^{-1/2}` on the disks);
* **`matchedCapForm_dirichletDense`** (input (2) of `hδ_nsFibres`);
* **`matchedCapSplitting`** (input (1)): `KerClosedSplitting` of the matched capped form into
  `X°_cap = matchedCapOutside` and the cap pair `matchedCapPair`, from the two density statements;
* **`matchedCapPairIso`** (input (3), `ICap`): the cap pairs of the matched capped bases of **any
  two** surfaces with the same `L`, `r₁`, `r₂` are isometric by `KerIso.refl` — the cap pair is
  the local model `capKerForm` of the weights `matchedWq L`, `matchedWm L` and the radii only;
* **`hδ_nsFibres_matched`**: `hδ` for two flat-neck NS fibres and their two matched capped bases,
  with (1)–(3) discharged up to the density statements, the remaining inputs being the four
  density statements, the capped spectral inputs and the exterior isometries `IX₁`, `IX₀`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.DirichletCancel ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Gluing.DirichletConcrete ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedSplit

section Matched

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (P : SpinAtlas S) (L : ℝ) {r₁ r₂ : ℝ}
  (h₁ : Real.sqrt 2 * capRadius L < r₁) (h₁' : r₁ < 1 / 4)
  (h₂ : Real.sqrt 2 * capRadius L < r₂) (h₂' : r₂ < 1 / 4)

/-- **The flat two-chart cut of the matched capped base** along `|z| = r₁` (first marked disk)
and `|z| = r₂` (second marked disk). -/
def matchedCappedCut₂ :
    FlatTwoChartCut (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) where
  C₁ := matchedCollar₁ B S hcharts A e₁ e₂ he₁ he₂ P L (h₁.trans h₁')
  C₂ := matchedCollar₂ B S hcharts A e₁ e₂ he₁ he₂ P L (h₁.trans h₁')
  r₁ := r₁
  r₂ := r₂
  lo₁ := h₁
  hi₁ := h₁'
  lo₂ := h₂
  hi₂ := h₂'
  le₁ := by change (1 / 4 : ℝ) ≤ 1; norm_num
  le₂ := by change (1 / 4 : ℝ) ≤ 1; norm_num
  disj := marked_disjoint B S e₁ e₂ he₁ he₂

theorem matched_spinFrameMetric_first {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L).weight e₁ z = matchedWq L z := by
  change spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₁ z = _
  rw [spinFrameMetric, matchedCappedBaseMetric_weight_first_inner B S hcharts A e₁ e₂ he₁ he₂ L
    hz.le]
  rfl

theorem matched_spinFrameMetric_second {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L).weight e₂ z = matchedWq L z := by
  change spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₂ z = _
  rw [spinFrameMetric, matchedCappedBaseMetric_weight_second_inner B S hcharts A e₁ e₂ he₁ he₂ L
    hz.le]
  rfl

theorem matched_area_first {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L).weight e₁ z *
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L).weight e₁ z = matchedWm L z := by
  rw [matched_spinFrameMetric_first B S hcharts A e₁ e₂ he₁ he₂ P L hz]
  change (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z * _ = _
  rw [matchedCappedBaseMetric_weight_first_inner B S hcharts A e₁ e₂ he₁ he₂ L hz.le]
  rfl

theorem matched_area_second {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L).weight e₂ z *
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L).weight e₂ z = matchedWm L z := by
  rw [matched_spinFrameMetric_second B S hcharts A e₁ e₂ he₁ he₂ P L hz]
  change (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z * _ = _
  rw [matchedCappedBaseMetric_weight_second_inner B S hcharts A e₁ e₂ he₁ he₂ L hz.le]
  rfl

/-- **The `CapCut` structure of the matched capped base.** -/
def matchedCapCut :
    CapCut (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) (matchedWq L) (matchedWm L)
      r₁ r₂ where
  T := (matchedCappedCut₂ B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂').toCut
  r₀₁ := rfl
  r₀₂ := rfl
  τ₁ := rfl
  τ₂ := rfl
  lt₁ := h₁'
  lt₂ := h₂'
  disk₁ := marked_first_disk B S e₁ he₁
  disk₂ := marked_second_disk B S e₂ he₂
  wq₁ _ hz := matched_spinFrameMetric_first B S hcharts A e₁ e₂ he₁ he₂ P L hz
  wq₂ _ hz := matched_spinFrameMetric_second B S hcharts A e₁ e₂ he₁ he₂ P L hz
  wm₁ _ hz := matched_area_first B S hcharts A e₁ e₂ he₁ he₂ P L hz
  wm₂ _ hz := matched_area_second B S hcharts A e₁ e₂ he₁ he₂ P L hz

variable (Pt : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- **The matched capped two-chart form** with cut radii `r₁`, `r₂`. -/
abbrev matchedCapForm :=
  twoChartClosedForm Pt (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
    (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
    (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂').T

theorem matchedCapForm_eq :
    matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt =
      (matchedCappedCut₂ B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂').form Pt := rfl

/-- `r₀ = r₁ = r₂` recovers `matchedCappedTwoCircleClosedForm`. -/
theorem matchedCapForm_eq_twoCircle {r₀ : ℝ} (h₀ : Real.sqrt 2 * capRadius L < r₀)
    (h₀' : r₀ < 1 / 4) :
    matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L h₀ h₀' h₀ h₀' Pt =
      matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₀ h₀' Pt := rfl

/-- **Input (2): `DirichletDense` for the matched capped form.** -/
theorem matchedCapForm_dirichletDense {s : ℝ} (hs : 0 < s) :
    DirichletDense ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt).toFormData
      s hs) :=
  twoChart_dirichletDense Pt _ _ _ hs

theorem pos_of_matched (h : Real.sqrt 2 * capRadius L < r₁) : 0 < r₁ :=
  (mul_pos (Real.sqrt_pos.2 (by norm_num)) (capRadius_pos L)).trans h

/-- The restriction datum of the matched capped base to the matched cap-pair model. -/
theorem matchedCapRestrData :
    RestrData (capQ r₁ r₂ (continuous_matchedWq L) (matchedWq_nonneg L))
      (capM r₁ r₂ (continuous_matchedWm L) (matchedWm_nonneg L))
      (capγ (pos_of_matched L h₁) (pos_of_matched L h₂))
      (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt) (gReal Pt)
      (capRestrSmooth (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂') Pt) :=
  capRestrData _ Pt _ _ _ _ _ _

/-- **The matched cap pair** (a local model: depends on `L`, `r₁`, `r₂` only). -/
abbrev matchedCapPair :=
  capCutKerForm (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂') Pt
    (continuous_matchedWq L) (matchedWq_nonneg L) (continuous_matchedWm L) (matchedWm_nonneg L)
    (pos_of_matched L h₁) (pos_of_matched L h₂)

/-- **`X°_cap`**: the outside piece of the matched capped base. -/
abbrev matchedCapOutside :=
  capCutOutside (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂') Pt
    (continuous_matchedWq L) (matchedWq_nonneg L) (continuous_matchedWm L) (matchedWm_nonneg L)
    (pos_of_matched L h₁) (pos_of_matched L h₂)

/-- **Input (1): the splitting of the matched capped base** into `X°_cap` and the cap pair, from
the two density statements. -/
def matchedCapSplitting
    (hDa : ModelDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt))
    (hDo : OutsideDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt)) :
    KerClosedSplitting
      (KerClosedForm.ofClosedForm (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt))
      (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt)
      (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt) :=
  capCutSplitting _ Pt _ _ _ _ _ _ hDa hDo

end Matched

/-! ### Two members -/

section Two

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first) (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (P₁ : SpinAtlas S₁) (Pt₁ : ComplexFibreFiniteFramePartition (spinLineAtlas P₁))
variable {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first) (he₂₀ : S₀.chart e₂₀ = B₀.second)
  (P₀ : SpinAtlas S₀) (Pt₀ : ComplexFibreFiniteFramePartition (spinLineAtlas P₀))
variable (L : ℝ) {r₁ r₂ : ℝ}
  (h₁ : Real.sqrt 2 * capRadius L < r₁) (h₁' : r₁ < 1 / 4)
  (h₂ : Real.sqrt 2 * capRadius L < r₂) (h₂' : r₂ < 1 / 4)

/-- **Input (3), `ICap`: the cap pairs of the matched capped bases of two surfaces with the same
`L` and cut radii are isometric**, by `KerIso.refl` (both are the local model of
`matchedWq L`, `matchedWm L`, `r₁`, `r₂`). -/
def matchedCapPairIso :
    KerIso (matchedCapPair B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L h₁ h₁' h₂ h₂' Pt₁)
      (matchedCapPair B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L h₁ h₁' h₂ h₂' Pt₀) :=
  KerIso.refl _

end Two

/-! ### `hδ` for two NS fibres and their matched capped bases -/

section Hδ

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  (B₁ : BaseCharts X₁) (τ₁ : Parameter) (S₁ : FiniteHolAtlas X₁) (P₁ : SpinAtlas S₁)
  (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first) (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (Pt₁ : ComplexFibreFiniteFramePartition
    (plumbingSpinLineAtlas B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
  (Pc₁ : ComplexFibreFiniteFramePartition (spinLineAtlas P₁))
variable {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₀ : BaseCharts X₀) (τ₀ : Parameter) (S₀ : FiniteHolAtlas X₀) (P₀ : SpinAtlas S₀)
  (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first) (he₂₀ : S₀.chart e₂₀ = B₀.second)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (Pt₀ : ComplexFibreFiniteFramePartition
    (plumbingSpinLineAtlas B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
  (Pc₀ : ComplexFibreFiniteFramePartition (spinLineAtlas P₀))
variable {ρ₁ ρ₂ : ℝ} (h₁₁ : 4 * ‖τ₁.value‖ < ρ₁) (h₁₀ : 4 * ‖τ₀.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
  (h₂ : ρ₂ < 1 / 4)
variable (L : ℝ) {r₁ r₂ : ℝ}
  (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
  (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)

/-- **`hδ` for two flat-neck NS fibres and their two matched capped bases** (target T5).

Discharged: the fibre side (`hδ_nsFibres`), the capped `DirichletDense`
(`matchedCapForm_dirichletDense`), the capped splittings' structure (`matchedCapSplitting`: the
cap-pair model, the restriction, trace compatibility, the outside piece) and `ICap`
(`matchedCapPairIso`, `KerIso.refl`). **Residual inputs**: the model and outside density
statements `hDa₁, hDo₁, hDa₀, hDo₀` of the two capped bases, their spectral inputs `Sc₁, Sc₀`,
and the exterior isometries `IX₁, IX₀` (`X°_fib ≅ X°_cap`). The cap radii `r₁, r₂` are shared by
both members (for the actual cut matching the fibre cut `ρ₁ < ρ₂`: `r₁ = ρ₂`, `r₂ = |τ|/ρ₁`,
the same for both members when `|τ₁| = |τ₀|`). -/
theorem hδ_nsFibres_matched {s : ℝ} (hs : 0 < s)
    (Sf₁ : KreinSpectralInputs (nsForm B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂)
      s hs)
    (Sf₀ : KreinSpectralInputs (nsForm B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂)
      s hs)
    (hDa₁ : ModelDense
      (matchedCapRestrData B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁))
    (hDo₁ : OutsideDense
      (matchedCapRestrData B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁))
    (hDa₀ : ModelDense
      (matchedCapRestrData B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀))
    (hDo₀ : OutsideDense
      (matchedCapRestrData B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀))
    (Sc₁ : KreinSpectralInputs
      (matchedCapForm B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁) s hs)
    (Sc₀ : KreinSpectralInputs
      (matchedCapForm B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀) s hs)
    (IX₁ : KerIso (nsOutside B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂)
      (matchedCapOutside B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁))
    (IX₀ : KerIso (nsOutside B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂)
      (matchedCapOutside B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀)) :
    ∀ t, 0 < t → spectralTrace Sf₁.m t - spectralTrace Sf₀.m t - spectralTrace Sc₁.m t +
      spectralTrace Sc₀.m t = 0 :=
  hδ_nsFibres B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁
    B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₁ h₁₀ h₁₂ h₂ hs Sf₁ Sf₀
    (matchedCapSplitting B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁ hDa₁ hDo₁)
    (matchedCapSplitting B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀ hDa₀ hDo₀)
    (matchedCapForm_dirichletDense B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁ hs)
    (matchedCapForm_dirichletDense B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀ hs)
    Sc₁ Sc₀
    (matchedCapPairIso B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ Pc₁ B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀
      he₂₀ P₀ Pc₀ L k₁ k₁' k₂ k₂')
    IX₁ IX₀

end Hδ

end ArithCoh.Jorgenson.Gluing.CappedSplit
