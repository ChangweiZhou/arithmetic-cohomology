module

public import RequestProject.Jorgenson.Gluing.CappedSplitModel
public import RequestProject.Jorgenson.Gluing.CappedSplitDense
public import RequestProject.Jorgenson.Gluing.CappedHSChart

/-!
# Capped splittings, part 4: restriction of a capped surface to the cap-pair model (T5)

Let `T` be a two-chart cut of an AtlasPort surface (`TwoChartCut`, circles `|z| = rᵢ` with twist
`½` in two charts with disjoint sources) such that both charts contain the closed unit disk and,
on `|z| < ¼`, the line metric is `wq` and area × line metric is `wm` in both charts (`CapCut`).
Then:

* `two_region_dbar_le`, `two_region_scalar_le`: the energies over a region of one chart plus a
  region of the other chart are at most the total energies (partition collapse in each chart,
  disjoint pull-backs);
* `capRestrSmooth`: smooth section `f ↦ (ζ F_{j₁}, ζ F_{j₂}) ∈ capPre` (`ζ` a bump `= 1` on
  `|z| ≤ ¼`, supported in `|z| ≤ ½`);
* **`capRestrData`**: `RestrData` for `twoChartClosedForm` and the cap model: energies
  `capQb (ρ f) = Σᵢ ∫_{|z|<rᵢ} ∂̄-density`, `capMb (ρ f) = Σᵢ ∫_{|z|<rᵢ} L²-density`, both
  `≤` the total energies, and the model trace is the surface trace;
* hence (`CappedSplitGraph`) the restriction `ρc`, the cap-pair `KerClosedForm`
  `capCutKerForm` (trace onto by inheritance), the outside piece `capCutOutside` (`X°_cap`) and
  **`capCutSplitting`** (from the two density statements);
* **`capCutKerIso`** (`ICap`): for two such cuts (on two different surfaces) with the same weights
  and radii, the cap pairs are isometric — `KerIso.refl`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean (localDbar chartDbar chartDbar_apply dbarCoefficient)
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedSplit

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-! ### Two regions in two disjoint charts -/

section TwoRegion

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
  {j₁ j₂ : 𝔛.ι} (hd : Disjoint (complexFibreLineFrameChart 𝔛 j₁).source
    (complexFibreLineFrameChart 𝔛 j₂).source)
  {R₁ R₂ : Set ℂ} (hR₁ : MeasurableSet R₁) (hR₂ : MeasurableSet R₂)
  (hR₁t : R₁ ⊆ (complexFibreLineFrameChart 𝔛 j₁).target)
  (hR₂t : R₂ ⊆ (complexFibreLineFrameChart 𝔛 j₂).target)

include hd in
theorem regionPull_disjoint (i : 𝔛.ι) :
    Disjoint (regionPull 𝔛 j₁ R₁ i) (regionPull 𝔛 j₂ R₂ i) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact hd.ne_of_mem h1.1.2 h2.1.2 rfl

/-- Sum of two indicator integrals of an integrable function over disjoint sets. -/
theorem integral_indicator_add_le {ρ : ℂ → ℝ} {S₁ S₂ : Set ℂ} (h : Disjoint S₁ S₂)
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hint : Integrable ρ) (hnn : ∀ z, 0 ≤ ρ z) :
    (∫ z, S₁.indicator ρ z) + ∫ z, S₂.indicator ρ z ≤ ∫ z, ρ z := by
  rw [← integral_add (hint.indicator hS₁) (hint.indicator hS₂)]
  refine integral_mono ((hint.indicator hS₁).add (hint.indicator hS₂)) hint fun z => ?_
  dsimp only
  by_cases h1 : z ∈ S₁
  · have h2 : z ∉ S₂ := Set.disjoint_left.mp h h1
    rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
  · rw [indicator_of_notMem h1, zero_add]
    by_cases h2 : z ∈ S₂
    · rw [indicator_of_mem h2]
    · rw [indicator_of_notMem h2]; exact hnn z

include hd hR₁ hR₂ hR₁t hR₂t in
/-- **Two-region ∂̄-energy ≤ total ∂̄-energy.** -/
theorem two_region_dbar_le :
    (∫ z, R₁.indicator (complexFibreLineDbarEnergyDensity 𝔛 H f j₁) z) +
        ∫ z, R₂.indicator (complexFibreLineDbarEnergyDensity 𝔛 H f j₂) z ≤
      complexFibreIntegratedDbarEnergy 𝔛 P H f := by
  rw [← region_dbar_partition P H f j₁ hR₁ hR₁t, ← region_dbar_partition P H f j₂ hR₂ hR₂t,
    ← Finset.sum_add_distrib]
  have e : ∀ (j : 𝔛.ι) (R : Set ℂ) (i : P.frames), (fun z => complexFibrePartitionChartWeight 𝔛 P i z *
      (regionPull 𝔛 j R i.val).indicator (complexFibreLineDbarEnergyDensity 𝔛 H f i.val) z) =
      (regionPull 𝔛 j R i.val).indicator (complexFibreSupportedDbarEnergyDensity 𝔛 P H f i) := by
    intro j R i; funext z
    by_cases hm : z ∈ regionPull 𝔛 j R i.val
    · simp [indicator_of_mem hm, complexFibreSupportedDbarEnergyDensity]
    · simp [indicator_of_notMem hm]
  simp only [e]
  unfold complexFibreIntegratedDbarEnergy
  refine Finset.sum_le_sum fun i _ => ?_
  exact integral_indicator_add_le (regionPull_disjoint hd i.val) (measurableSet_regionPull hR₁ _)
    (measurableSet_regionPull hR₂ _) (complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H f i)
    (complexFibreSupportedDbarEnergyDensity_nonneg 𝔛 P H f i)

include hd hR₁ hR₂ hR₁t hR₂t in
/-- **Two-region `L²` energy ≤ total `L²` energy.** -/
theorem two_region_scalar_le :
    (∫ z, R₁.indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f j₁) z) +
        ∫ z, R₂.indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f j₂) z ≤
      complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
  rw [← region_scalar_partition P H A f j₁ hR₁ hR₁t, ← region_scalar_partition P H A f j₂ hR₂ hR₂t,
    ← Finset.sum_add_distrib]
  have e : ∀ (j : 𝔛.ι) (R : Set ℂ) (i : P.frames), (fun z => complexFibrePartitionChartWeight 𝔛 P i z *
      (regionPull 𝔛 j R i.val).indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f i.val) z) =
      (regionPull 𝔛 j R i.val).indicator (complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i) := by
    intro j R i; funext z
    by_cases hm : z ∈ regionPull 𝔛 j R i.val
    · simp [indicator_of_mem hm, complexFibreSupportedScalarEnergyDensity]
    · simp [indicator_of_notMem hm]
  simp only [e]
  unfold complexFibreIntegratedScalarEnergy
  refine Finset.sum_le_sum fun i _ => ?_
  exact integral_indicator_add_le (regionPull_disjoint hd i.val) (measurableSet_regionPull hR₁ _)
    (measurableSet_regionPull hR₂ _)
    (complexFibreSupportedScalarEnergyDensity_integrable 𝔛 P A H f i)
    (complexFibreSupportedScalarEnergyDensity_nonneg 𝔛 P A H f i)

end TwoRegion

/-! ### The cut data -/

/-- **A capped two-chart cut**: a `TwoChartCut` with twist `½` at radii `r₁, r₂ < ¼`, charts
containing the closed unit disk, and line metric `wq`, area × line metric `wm` on `|z| < ¼` in
both charts. -/
structure CapCut (Ar : ComplexFibreSmoothAreaDensity 𝔛)
    (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛) (wq wm : ℂ → ℝ) (r₁ r₂ : ℝ) where
  T : TwoChartCut 𝔛
  r₀₁ : T.c₁.r₀ = r₁
  r₀₂ : T.c₂.r₀ = r₂
  τ₁ : T.c₁.τ = 1 / 2
  τ₂ : T.c₂.τ = 1 / 2
  lt₁ : r₁ < 1 / 4
  lt₂ : r₂ < 1 / 4
  disk₁ : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 T.c₁.j).target
  disk₂ : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 T.c₂.j).target
  wq₁ : ∀ z : ℂ, ‖z‖ < 1 / 4 → Hm.weight T.c₁.j z = wq z
  wq₂ : ∀ z : ℂ, ‖z‖ < 1 / 4 → Hm.weight T.c₂.j z = wq z
  wm₁ : ∀ z : ℂ, ‖z‖ < 1 / 4 → Ar.weight T.c₁.j z * Hm.weight T.c₁.j z = wm z
  wm₂ : ∀ z : ℂ, ‖z‖ < 1 / 4 → Ar.weight T.c₂.j z * Hm.weight T.c₂.j z = wm z

/-! ### The cutoff -/

/-- The bump `= 1` on `|z| ≤ ¼`, supported in `|z| ≤ ½`. -/
def capBump : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The cutoff function. -/
def capζ : ℂ → ℝ := capBump

theorem capζ_contDiff : ContDiff ℝ ∞ capζ := capBump.contDiff

theorem capζ_hasCompactSupport : HasCompactSupport capζ := capBump.hasCompactSupport

theorem capζ_tsupport : tsupport capζ = closedBall 0 (1 / 2) := capBump.tsupport_eq

theorem capζ_one {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : capζ z = 1 :=
  capBump.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz)

theorem capζ_eventually_one {z : ℂ} (hz : ‖z‖ < 1 / 4) : (capζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1 := by
  have h : ball (0 : ℂ) (1 / 4) ∈ 𝓝 z := isOpen_ball.mem_nhds (by rwa [mem_ball, dist_zero_right])
  filter_upwards [h] with w hw
  rw [mem_ball, dist_zero_right] at hw
  exact capζ_one hw.le

theorem capζ_tsupport_subset {t : Set ℂ} (ht : closedBall (0 : ℂ) 1 ⊆ t) : tsupport capζ ⊆ t := by
  rw [capζ_tsupport]; exact (closedBall_subset_closedBall (by norm_num)).trans ht

/-! ### The restriction of smooth sections -/

section Restr

variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  {wq wm : ℂ → ℝ} {r₁ r₂ : ℝ} (D : CapCut Ar Hm wq wm r₁ r₂)
  (Pt : ComplexFibreFiniteFramePartition 𝔛)

/-- The cut-off chart coefficient `ζ · F_j`. -/
def cutCoeff (F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι) : ℂ → ℂ :=
  fun z => (capζ z : ℂ) * complexFibreOriginalLineCoefficient 𝔛 F j z

theorem cutCoeff_eq_test (F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι)
    (ht : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    cutCoeff F j = ⇑(complexFibreLocalizedChartTest 𝔛 F j
      (chartCutoff 𝔛 j capζ capζ_contDiff capζ_hasCompactSupport (capζ_tsupport_subset ht))) := by
  funext z
  change _ = capζ z • complexFibreOriginalLineCoefficient 𝔛 F j z
  rw [Complex.real_smul]; rfl

theorem contDiff_cutCoeff (F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι)
    (ht : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ContDiff ℝ ∞ (cutCoeff F j) := by
  rw [cutCoeff_eq_test F j ht]
  exact (complexFibreLocalizedChartTest 𝔛 F j _).contDiff

theorem cutCoeff_of_lt (F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 4) : cutCoeff F j z = complexFibreOriginalLineCoefficient 𝔛 F j z := by
  rw [cutCoeff, capζ_one hz, Complex.ofReal_one, one_mul]

theorem localDbar_cutCoeff (F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι)
    (ht : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) {z : ℂ}
    (hz : ‖z‖ < 1 / 4) :
    localDbar (cutCoeff F j) z = complexFibreOriginalLineDbarCoefficient 𝔛 F j z := by
  have hzt : z ∈ (complexFibreLineFrameChart 𝔛 j).target :=
    ht (by rw [mem_closedBall, dist_zero_right]; linarith)
  rw [cutCoeff_eq_test F j ht, ← chartDbar_apply]
  exact complexFibreLocalizedChartTest_dbar_eq 𝔛 F j _ hzt (capζ_eventually_one hz)

theorem cutCoeff_add (F G : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι) :
    cutCoeff (F + G) j = cutCoeff F j + cutCoeff G j := by
  funext z
  simp only [cutCoeff, Pi.add_apply, complexFibreOriginalLineCoefficient_add]; ring

theorem cutCoeff_smul (a : ℂ) (F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι) :
    cutCoeff (a • F) j = fun z => a * cutCoeff F j z := by
  funext z
  simp only [cutCoeff, complexFibreOriginalLineCoefficient_smul]; ring

/-- **The restriction of smooth sections to the cap-pair predomain.** -/
def capRestrSmooth : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm →ₗ[ℝ] capPre where
  toFun f := ⟨(cutCoeff (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.T.c₁.j,
      cutCoeff (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.T.c₂.j),
    contDiff_cutCoeff _ _ D.disk₁, contDiff_cutCoeff _ _ D.disk₂⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add, Prod.mk_add_mk, cutCoeff_add]
  map_smul' c f := by
    apply Subtype.ext
    simp only [RingHom.id_apply, Submodule.coe_smul, Prod.smul_mk]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c f, map_smul, cutCoeff_smul, cutCoeff_smul]
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_) <;>
      simp [Complex.real_smul]

theorem capRestrSmooth_fst (f) : ((capRestrSmooth D Pt f : capPre) : (ℂ → ℂ) × (ℂ → ℂ)).1 =
    cutCoeff (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.T.c₁.j := rfl
theorem capRestrSmooth_snd (f) : ((capRestrSmooth D Pt f : capPre) : (ℂ → ℂ) × (ℂ → ℂ)).2 =
    cutCoeff (complexFibreLineEnergySectionEquiv _ _ _ _ f) D.T.c₂.j := rfl

/-! ### Energies of the restriction -/

theorem ball_subset_target {j : 𝔛.ι}
    (ht : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) {r : ℝ}
    (hr : r < 1 / 4) : ball (0 : ℂ) r ⊆ (complexFibreLineFrameChart 𝔛 j).target := fun z hz => by
  rw [mem_ball, dist_zero_right] at hz
  exact ht (by rw [mem_closedBall, dist_zero_right]; linarith)

theorem wPair_dbar_cutCoeff (F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) {j : 𝔛.ι}
    (ht : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) {r : ℝ}
    (hr : r < 1 / 4) (hw : ∀ z : ℂ, ‖z‖ < 1 / 4 → Hm.weight j z = wq z) :
    wPair wq r (localDbar (cutCoeff F j)) (localDbar (cutCoeff F j)) =
      ∫ z, (ball (0 : ℂ) r).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm F j) z := by
  rw [wPair_self, integral_indicator measurableSet_ball]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  rw [mem_ball, dist_zero_right] at hz
  have hz4 : ‖z‖ < 1 / 4 := hz.trans hr
  rw [localDbar_cutCoeff F j ht hz4, complexFibreLineDbarEnergyDensity, hw z hz4,
    Complex.normSq_eq_norm_sq]

theorem wPair_mass_cutCoeff (F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) {j : 𝔛.ι}
    {r : ℝ} (hr : r < 1 / 4)
    (hw : ∀ z : ℂ, ‖z‖ < 1 / 4 → Ar.weight j z * Hm.weight j z = wm z) :
    wPair wm r (cutCoeff F j) (cutCoeff F j) =
      ∫ z, (ball (0 : ℂ) r).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm F j) z := by
  rw [wPair_self, integral_indicator measurableSet_ball]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  rw [mem_ball, dist_zero_right] at hz
  have hz4 : ‖z‖ < 1 / 4 := hz.trans hr
  rw [cutCoeff_of_lt F j hz4.le, complexFibreLineScalarEnergyDensity, ← hw z hz4,
    Complex.normSq_eq_norm_sq]
  ring

theorem capQb_restr_le (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    capQb wq r₁ r₂ (capRestrSmooth D Pt f) (capRestrSmooth D Pt f) ≤
      complexFibreIntegratedDbarEnergy 𝔛 Pt Hm (complexFibreLineEnergySectionEquiv _ _ _ _ f) := by
  unfold capQb
  rw [capRestrSmooth_fst, capRestrSmooth_snd, wPair_dbar_cutCoeff _ D.disk₁ D.lt₁ D.wq₁,
    wPair_dbar_cutCoeff _ D.disk₂ D.lt₂ D.wq₂]
  exact two_region_dbar_le Pt Hm _ D.T.disj measurableSet_ball measurableSet_ball
    (ball_subset_target D.disk₁ D.lt₁) (ball_subset_target D.disk₂ D.lt₂)

theorem capMb_restr_le (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    capMb wm r₁ r₂ (capRestrSmooth D Pt f) (capRestrSmooth D Pt f) ≤
      complexFibreIntegratedScalarEnergy 𝔛 Pt Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) := by
  unfold capMb
  rw [capRestrSmooth_fst, capRestrSmooth_snd, wPair_mass_cutCoeff _ D.lt₁ D.wm₁,
    wPair_mass_cutCoeff _ D.lt₂ D.wm₂]
  exact two_region_scalar_le Pt Ar Hm _ D.T.disj measurableSet_ball measurableSet_ball
    (ball_subset_target D.disk₁ D.lt₁) (ball_subset_target D.disk₂ D.lt₂)

/-! ### Traces of the restriction -/

theorem capTrace_cutCoeff_eq (c : NeckCircle 𝔛) {r : ℝ} (hr : 0 < r) (hcr : c.r₀ = r)
    (hτ : c.τ = 1 / 2) (hr4 : r < 1 / 4) (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    (hg : ContDiff ℝ ∞ (cutCoeff (complexFibreLineEnergySectionEquiv _ _ _ _ f) c.j)) :
    capTrace hr (cutCoeff (complexFibreLineEnergySectionEquiv _ _ _ _ f) c.j) hg =
      traceSmooth c Pt Ar Hm f := by
  ext n
  rw [capTrace_apply, traceSmooth_apply]
  change _ = (c.factor n : ℂ) * circleCoeff c.r₀ (complexFibreOriginalLineCoefficient 𝔛
    (complexFibreLineEnergySectionEquiv _ _ _ _ f) c.j) n
  have hf : c.factor n = capFactor r n := by
    rw [NeckCircle.factor, capFactor, hτ, hcr]
  rw [capCoord, hf, hcr]
  congr 1
  refine circleCoeff_congr (fun θ => ?_) n
  refine cutCoeff_of_lt _ _ ?_
  rw [norm_cyl, Real.exp_log hr]; exact hr4.le

/-- **The model trace of the restriction is the surface trace.** -/
theorem capγ_restr (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) :
    capγ hr₁ hr₂ (capRestrSmooth D Pt f) = (twoChartClosedForm Pt Ar Hm D.T).γ (gReal Pt f) := by
  rw [twoChartClosedForm_γ]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (capγ hr₁ hr₂ (capRestrSmooth D Pt f)).fst = (tcTrace Pt Ar Hm D.T (gReal Pt f)).fst
    rw [capγ_fst, tcTrace_fst, gReal_apply, neckTraceReal_ofSmooth]
    exact congrArg up (capTrace_cutCoeff_eq Pt D.T.c₁ hr₁ D.r₀₁ D.τ₁ D.lt₁ f _)
  · change (capγ hr₁ hr₂ (capRestrSmooth D Pt f)).snd = (tcTrace Pt Ar Hm D.T (gReal Pt f)).snd
    rw [capγ_snd, tcTrace_snd, gReal_apply, neckTraceReal_ofSmooth]
    exact congrArg up (capTrace_cutCoeff_eq Pt D.T.c₂ hr₂ D.r₀₂ D.τ₂ D.lt₂ f _)

/-! ### The restriction datum and the splitting -/

variable (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

/-- **The restriction datum** of a capped two-chart cut to the cap-pair model. -/
theorem capRestrData :
    RestrData (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂)
      (twoChartClosedForm Pt Ar Hm D.T) (gReal Pt) (capRestrSmooth D Pt) where
  dense := gReal_denseRange Pt
  q_le f := by
    rw [capQ_b]
    refine (capQb_restr_le D Pt f).trans (le_of_eq ?_)
    exact (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ f).symm
  m_le f := by
    rw [capM_b]
    refine (capMb_restr_le D Pt f).trans (le_of_eq ?_)
    exact (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ f).symm
  γ_eq f := capγ_restr D Pt hr₁ hr₂ f

/-- **The restriction `ρc`** of the capped surface to the cap-pair model. -/
abbrev capCutRestr :=
  graphRestr (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (gReal Pt)
    (capRestrSmooth D Pt)

/-- **The cap-pair piece** of a capped two-chart cut. -/
abbrev capCutKerForm := restrKerForm (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂)

/-- **The outside piece `X°_cap`** of a capped two-chart cut. -/
abbrev capCutOutside := restrOutside (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂)

/-- **The splitting of the capped surface into `X°_cap` and the cap pair**, from the two density
statements. -/
def capCutSplitting (hDa : ModelDense (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂))
    (hDo : OutsideDense (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂)) :
    KerClosedSplitting (KerClosedForm.ofClosedForm (twoChartClosedForm Pt Ar Hm D.T))
      (capCutOutside D Pt hcq hnq hcm hnm hr₁ hr₂) (capCutKerForm D Pt hcq hnq hcm hnm hr₁ hr₂) :=
  graphKerSplitting _ hDa hDo

end Restr

/-! ### `ICap` across two surfaces -/

section Two

variable {𝔐' : Type} [TopologicalSpace 𝔐'] [CompactSpace 𝔐'] [T2Space 𝔐'] {𝔛' : LineAtlas 𝔐'}
  {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  {Ar' : ComplexFibreSmoothAreaDensity 𝔛'} {Hm' : ComplexFibreSmoothLineCoefficientMetric 𝔛'}
  {wq wm : ℂ → ℝ} {r₁ r₂ : ℝ} (D : CapCut Ar Hm wq wm r₁ r₂) (D' : CapCut Ar' Hm' wq wm r₁ r₂)
  (Pt : ComplexFibreFiniteFramePartition 𝔛) (Pt' : ComplexFibreFiniteFramePartition 𝔛')
  (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

/-- **`ICap`: the cap pairs of two capped surfaces with the same cap weights and radii are
isometric** — they are the same `KerClosedForm` (the local model does not see the surface), so
the isometry is `KerIso.refl`. -/
def capCutKerIso :
    KerIso (capCutKerForm D Pt hcq hnq hcm hnm hr₁ hr₂)
      (capCutKerForm D' Pt' hcq hnq hcm hnm hr₁ hr₂) :=
  KerIso.refl _

end Two

end ArithCoh.Jorgenson.Gluing.CappedSplit
