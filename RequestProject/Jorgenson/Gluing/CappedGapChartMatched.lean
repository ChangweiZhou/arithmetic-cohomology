module

public import RequestProject.Jorgenson.Gluing.CappedGapChart
public import RequestProject.Jorgenson.Gluing.CappedHS

/-!
# The cap-side Poincaré inequality on the matched capped base (smooth sections)

The instantiation of `CappedGapChart` on the matched capped base at cap length `L`
(`matchedCappedBaseMetric … L`, cap radius `δ = capRadius L`): on `|z| ≤ ¼` of each marked chart
the metric is the convex cap `capProfile' δ` (`matchedCappedBaseMetric_weight_first_inner`), so

* `matchedCapDisc₁`, `matchedCapDisc₂`: the two marked charts carry cap discs (`R = ¼`, `R₁ = 1`);
* **`matchedCapped_poincare_first/_second`**: for every smooth section of the capped base whose
  chart representative vanishes on the gluing circle `|z| = r` (`0 < r ≤ ¼`),
  `(1/64) ∫_{|z| ≤ r} (L² density) ≤ ∫_{|z| ≤ r} (∂̄ density)`, uniformly in `L`;
* `CapDisc.energy_le_q`, **`matchedCapped_poincare_form_first/_second`**: the cap energy is
  bounded by the capped form `q` (the two-circle Krein form `matchedCappedTwoCircleClosedForm`,
  any partition; `cappedForm` is the instance with `spinAnalyticPartition P`), hence
  `(1/64) (cap mass) ≤ q(u, u)` for the graph element `u` of such a section.
-/

@[expose] public noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedGapChart

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

/-! ### The cap energy is bounded by the closed form -/

section Form

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  (D : CapDisc Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)
  {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] Bd)
  (hγ : Function.Surjective γ)

theorem CapDisc.energy_le_q (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) {r : ℝ}
    (hr : r ≤ D.R) :
    ∫ z, (closedBall (0 : ℂ) r).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.j) z ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q (gReal Pt f) (gReal Pt f) := by
  rw [gReal_apply, atlasClosedForm_q_ofSmooth]
  exact integral_region_dbarDensity_le Pt _ _ _ measurableSet_closedBall fun z hz =>
    D.mem_target' (by rw [mem_closedBall, dist_zero_right] at hz; linarith)

/-- **(3) at the level of the closed form**: `(1/64) (cap mass) ≤ q(u, u)` for the graph element
`u` of a smooth section vanishing on the circle `|z| = r` of the cap disc. -/
theorem CapDisc.poincare_form (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ D.R)
    (hzero : ∀ z : ℂ, ‖z‖ = r →
      chartRep 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.j z = 0) :
    1 / 64 * ∫ z, (closedBall (0 : ℂ) r).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.j) z ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q (gReal Pt f) (gReal Pt f) :=
  (D.poincare _ hr0 hr hzero).trans (D.energy_le_q Pt γ hγ f hr)

end Form

/-! ### The matched capped base -/

section Matched

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (P : SpinAtlas S) (L : ℝ)

/-- **The cap disc of the first marked chart** of the matched capped base. -/
def matchedCapDisc₁ :
    CapDisc (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) where
  j := e₁
  δ := capRadius L
  R := 1 / 4
  R₁ := 1
  δ_pos := capRadius_pos L
  R_pos := by norm_num
  lt := by norm_num
  sub := marked_first_disk B S e₁ he₁
  area := fun z hz => by
    change (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z = _
    exact matchedCappedBaseMetric_weight_first_inner B S hcharts A e₁ e₂ he₁ he₂ L hz
  metric := fun z hz => by
    change spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₁ z = _
    rw [spinFrameMetric, matchedCappedBaseMetric_weight_first_inner B S hcharts A e₁ e₂ he₁ he₂ L hz]

/-- **The cap disc of the second marked chart** of the matched capped base. -/
def matchedCapDisc₂ :
    CapDisc (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) where
  j := e₂
  δ := capRadius L
  R := 1 / 4
  R₁ := 1
  δ_pos := capRadius_pos L
  R_pos := by norm_num
  lt := by norm_num
  sub := marked_second_disk B S e₂ he₂
  area := fun z hz => by
    change (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z = _
    exact matchedCappedBaseMetric_weight_second_inner B S hcharts A e₁ e₂ he₁ he₂ L hz
  metric := fun z hz => by
    change spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₂ z = _
    rw [spinFrameMetric,
      matchedCappedBaseMetric_weight_second_inner B S hcharts A e₁ e₂ he₁ he₂ L hz]

variable {r : ℝ}

/-- **The cap-side Poincaré inequality on the first marked disc of the matched capped base**,
gap `1/64` uniform in the cap length `L`. -/
theorem matchedCapped_poincare_first (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (f : complexFibreOpenSmoothLineZeroSubmodule (spinLineAtlas P) ⊤)
    (hzero : ∀ z : ℂ, ‖z‖ = r → chartRep (spinLineAtlas P) f e₁ z = 0) :
    1 / 64 * ∫ z, (closedBall (0 : ℂ) r).indicator
        (complexFibreLineScalarEnergyDensity (spinLineAtlas P)
          (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) f e₁) z ≤
      ∫ z, (closedBall (0 : ℂ) r).indicator
        (complexFibreLineDbarEnergyDensity (spinLineAtlas P)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) f e₁) z :=
  (matchedCapDisc₁ B S hcharts A e₁ e₂ he₁ he₂ P L).poincare f hr0 hr hzero

/-- **The cap-side Poincaré inequality on the second marked disc of the matched capped base.** -/
theorem matchedCapped_poincare_second (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (f : complexFibreOpenSmoothLineZeroSubmodule (spinLineAtlas P) ⊤)
    (hzero : ∀ z : ℂ, ‖z‖ = r → chartRep (spinLineAtlas P) f e₂ z = 0) :
    1 / 64 * ∫ z, (closedBall (0 : ℂ) r).indicator
        (complexFibreLineScalarEnergyDensity (spinLineAtlas P)
          (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) f e₂) z ≤
      ∫ z, (closedBall (0 : ℂ) r).indicator
        (complexFibreLineDbarEnergyDensity (spinLineAtlas P)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) f e₂) z :=
  (matchedCapDisc₂ B S hcharts A e₁ e₂ he₁ he₂ P L).poincare f hr0 hr hzero

variable {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4)
  (Pt : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- **The cap-side Poincaré inequality against the capped form** (first marked disc, gluing
circle `|z| = r₀`): `(1/64) (cap mass) ≤ q(u, u)` for the graph element `u` of every smooth
section vanishing on the gluing circle, uniformly in `L`. -/
theorem matchedCapped_poincare_form_first
    (f : ComplexFibreLineEnergySection (spinLineAtlas P) Pt
      (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L))
    (hzero : ∀ z : ℂ, ‖z‖ = r₀ →
      chartRep (spinLineAtlas P) (complexFibreLineEnergySectionEquiv _ _ _ _ f) e₁ z = 0) :
    1 / 64 * ∫ z, (closedBall (0 : ℂ) r₀).indicator
        (complexFibreLineScalarEnergyDensity (spinLineAtlas P)
          (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) e₁) z ≤
      (matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ Pt).q
        (gReal Pt f) (gReal Pt f) :=
  (matchedCapDisc₁ B S hcharts A e₁ e₂ he₁ he₂ P L).poincare_form Pt _ _ f
    ((mul_pos (Real.sqrt_pos.2 (by norm_num)) (capRadius_pos L)).trans h₁) h₂.le hzero

/-- **The cap-side Poincaré inequality against the capped form** (second marked disc). -/
theorem matchedCapped_poincare_form_second
    (f : ComplexFibreLineEnergySection (spinLineAtlas P) Pt
      (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L))
    (hzero : ∀ z : ℂ, ‖z‖ = r₀ →
      chartRep (spinLineAtlas P) (complexFibreLineEnergySectionEquiv _ _ _ _ f) e₂ z = 0) :
    1 / 64 * ∫ z, (closedBall (0 : ℂ) r₀).indicator
        (complexFibreLineScalarEnergyDensity (spinLineAtlas P)
          (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) e₂) z ≤
      (matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ Pt).q
        (gReal Pt f) (gReal Pt f) :=
  (matchedCapDisc₂ B S hcharts A e₁ e₂ he₁ he₂ P L).poincare_form Pt _ _ f
    ((mul_pos (Real.sqrt_pos.2 (by norm_num)) (capRadius_pos L)).trans h₁) h₂.le hzero

end Matched

end ArithCoh.Jorgenson.Gluing.CappedGapChart
