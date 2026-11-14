module

public import RequestProject.Jorgenson.Gluing.CappedSplitMatched

/-!
# Capped splittings, part 6: the model density is a local statement (T5, capped side)

The model density `hDa` (`ModelDense`) of a capped two-chart cut asks for approximations of
zero-trace cap-pair elements by restrictions of **global** sections without outside part. Here it
is reduced to a statement about the **local model alone** (`CapLocalDense`, independent of the
surface, so proved once for all surfaces with the same cap weights and radii):

* `CapLocalDense`: every zero-trace element of the cap-pair space is a limit of graph elements
  `gΦV x` of pairs `x = (g₁, g₂)` of smooth functions with `tsupport gᵢ ⊆ {|z| < rᵢ}`;
* `capPairSection x`: the global section `T_{j₁} g₁ + T_{j₂} g₂` (global chart-test sections);
  its restriction is `x` (`capRestrSmooth_capPairSection`), it has no energy outside the disks
  (`two_region_dbar_eq`, `two_region_scalar_eq`) and zero trace, so its outside restriction
  vanishes (`restrOutRestr_capPairSection`);
* **`modelDense_of_local`**: `CapLocalDense → ModelDense`, for every `CapCut`;
* `hδ_nsFibres_matched_local`: `hδ_nsFibres_matched` with `hDa₁`, `hDa₀` replaced by the single
  local statement for the matched weights.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions Manifold
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedSplit

/-! ### The local density statement -/

section Local

variable {wq wm : ℂ → ℝ} (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

/-- The pairs of smooth functions supported in the open disks `|z| < rᵢ`. -/
def capSupp (r₁ r₂ : ℝ) : Set capPre :=
  {x | tsupport x.1.1 ⊆ ball (0 : ℂ) r₁ ∧ tsupport x.1.2 ⊆ ball (0 : ℂ) r₂}

/-- **The local `H¹₀` density of the cap pair**: zero-trace elements of the cap-pair space are
limits of pairs of smooth functions supported in the open disks. (A statement about the local
model only.) -/
def CapLocalDense : Prop :=
  ∀ w : capV hcq hnq hcm hnm hr₁ hr₂,
    gγ (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) w = 0 →
      w ∈ closure (gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) '' capSupp r₁ r₂)

end Local

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-! ### Two-region equalities -/

section TwoRegionEq

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
  {j₁ j₂ : 𝔛.ι} (hd : Disjoint (complexFibreLineFrameChart 𝔛 j₁).source
    (complexFibreLineFrameChart 𝔛 j₂).source)
  {R₁ R₂ : Set ℂ} (hR₁ : MeasurableSet R₁) (hR₂ : MeasurableSet R₂)
  (hR₁t : R₁ ⊆ (complexFibreLineFrameChart 𝔛 j₁).target)
  (hR₂t : R₂ ⊆ (complexFibreLineFrameChart 𝔛 j₂).target)

theorem integral_indicator_add_eq {ρ : ℂ → ℝ} {S₁ S₂ : Set ℂ} (h : Disjoint S₁ S₂)
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hint : Integrable ρ)
    (h0 : ∀ z, z ∉ S₁ → z ∉ S₂ → ρ z = 0) :
    (∫ z, S₁.indicator ρ z) + ∫ z, S₂.indicator ρ z = ∫ z, ρ z := by
  rw [← integral_add (hint.indicator hS₁) (hint.indicator hS₂)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases h1 : z ∈ S₁
  · have h2 : z ∉ S₂ := Set.disjoint_left.mp h h1
    rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
  · rw [indicator_of_notMem h1, zero_add]
    by_cases h2 : z ∈ S₂
    · rw [indicator_of_mem h2]
    · rw [indicator_of_notMem h2, h0 z h1 h2]

include hd hR₁ hR₂ hR₁t hR₂t in
/-- **Two-region ∂̄-energy = total** for sections supported in the two regions. -/
theorem two_region_dbar_eq
    (hsupp : ∀ i z, z ∉ regionPull 𝔛 j₁ R₁ i → z ∉ regionPull 𝔛 j₂ R₂ i →
      complexFibreOriginalLineDbarCoefficient 𝔛 f i z = 0) :
    (∫ z, R₁.indicator (complexFibreLineDbarEnergyDensity 𝔛 H f j₁) z) +
        ∫ z, R₂.indicator (complexFibreLineDbarEnergyDensity 𝔛 H f j₂) z =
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
  refine Finset.sum_congr rfl fun i _ => ?_
  refine integral_indicator_add_eq (regionPull_disjoint hd i.val) (measurableSet_regionPull hR₁ _)
    (measurableSet_regionPull hR₂ _) (complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H f i)
    fun z h1 h2 => ?_
  simp [complexFibreSupportedDbarEnergyDensity, complexFibreLineDbarEnergyDensity,
    hsupp i.val z h1 h2]

include hd hR₁ hR₂ hR₁t hR₂t in
/-- **Two-region `L²` energy = total** for sections supported in the two regions. -/
theorem two_region_scalar_eq
    (hsupp : ∀ i z, z ∉ regionPull 𝔛 j₁ R₁ i → z ∉ regionPull 𝔛 j₂ R₂ i →
      complexFibreOriginalLineCoefficient 𝔛 f i z = 0) :
    (∫ z, R₁.indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f j₁) z) +
        ∫ z, R₂.indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f j₂) z =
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
  refine Finset.sum_congr rfl fun i _ => ?_
  refine integral_indicator_add_eq (regionPull_disjoint hd i.val) (measurableSet_regionPull hR₁ _)
    (measurableSet_regionPull hR₂ _)
    (complexFibreSupportedScalarEnergyDensity_integrable 𝔛 P A H f i) fun z h1 h2 => ?_
  simp [complexFibreSupportedScalarEnergyDensity, complexFibreLineScalarEnergyDensity,
    hsupp i.val z h1 h2]

end TwoRegionEq

/-! ### The global section of a supported pair -/

section Section

variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  {wq wm : ℂ → ℝ} {r₁ r₂ : ℝ} (D : CapCut Ar Hm wq wm r₁ r₂)
  (Pt : ComplexFibreFiniteFramePartition 𝔛)

theorem hasCompactSupport_of_tsupport_ball {g : ℂ → ℂ} {r : ℝ} (h : tsupport g ⊆ ball 0 r) :
    HasCompactSupport g :=
  (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset (isClosed_tsupport g)
    (h.trans ball_subset_closedBall)

theorem tsupport_subset_target {g : ℂ → ℂ} {r : ℝ} (h : tsupport g ⊆ ball 0 r) (hr : r < 1 / 4)
    {j : 𝔛.ι} (ht : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    tsupport g ⊆ (complexFibreLineFrameChart 𝔛 j).target :=
  h.trans (ball_subset_target ht hr)

/-- The chart test function of a smooth function supported in `|z| < r`. -/
def diskTest {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) {r : ℝ} (h : tsupport g ⊆ ball 0 r)
    (hr : r < 1 / 4) {j : 𝔛.ι} (ht : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ) :=
  ⟨g, hg, hasCompactSupport_of_tsupport_ball h, tsupport_subset_target h hr ht⟩

theorem coe_diskTest {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) {r : ℝ} (h : tsupport g ⊆ ball 0 r)
    (hr : r < 1 / 4) {j : 𝔛.ι} (ht : closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ⇑(diskTest hg h hr ht) = g := rfl

variable (x : capPre) (hx : x ∈ capSupp r₁ r₂)

/-- **The global section of a supported pair**: the sum of the two global chart-test sections. -/
def capPairSmooth : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  complexFibreGlobalChartTestSection 𝔛 D.T.c₁.j (diskTest (capPre_fst x) hx.1 D.lt₁ D.disk₁) +
    complexFibreGlobalChartTestSection 𝔛 D.T.c₂.j (diskTest (capPre_snd x) hx.2 D.lt₂ D.disk₂)

/-- The same section in the energy-section type. -/
def capPairSection : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm :=
  (complexFibreLineEnergySectionEquiv 𝔛 Pt Ar Hm).symm (capPairSmooth D x hx)

theorem equiv_capPairSection :
    complexFibreLineEnergySectionEquiv 𝔛 Pt Ar Hm (capPairSection D Pt x hx) =
      capPairSmooth D x hx := LinearEquiv.apply_symm_apply _ _

theorem not_mem_regionPull_other {i j : 𝔛.ι}
    (hd : Disjoint (complexFibreLineFrameChart 𝔛 i).source (complexFibreLineFrameChart 𝔛 j).source)
    (R : Set ℂ) (z : ℂ) (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    z ∉ regionPull 𝔛 j R i := fun h =>
  hd.ne_of_mem ((complexFibreLineFrameChart 𝔛 i).map_target hz) h.1.2 rfl

/-- Coefficients of the pair section in the first chart. -/
theorem coeff_capPairSmooth_fst (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (capPairSmooth D x hx) D.T.c₁.j z = x.1.1 z := by
  classical
  rw [capPairSmooth, complexFibreOriginalLineCoefficient_add,
    complexFibreOriginalLineCoefficient_supportedChartTest_self, coe_diskTest]
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 D.T.c₁.j).target
  · rw [(globalChartTest_supp 𝔛 D.T.c₂.j _ (subset_univ _) D.T.c₁.j z
      (not_mem_regionPull_other D.T.disj univ z hz)).1, add_zero]
  · simp [complexFibreOriginalLineCoefficient, hz]

/-- Coefficients of the pair section in the second chart. -/
theorem coeff_capPairSmooth_snd (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (capPairSmooth D x hx) D.T.c₂.j z = x.1.2 z := by
  classical
  rw [capPairSmooth, complexFibreOriginalLineCoefficient_add,
    complexFibreOriginalLineCoefficient_supportedChartTest_self, coe_diskTest]
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 D.T.c₂.j).target
  · rw [(globalChartTest_supp 𝔛 D.T.c₁.j _ (subset_univ _) D.T.c₂.j z
      (not_mem_regionPull_other D.T.disj.symm univ z hz)).1, zero_add]
  · simp [complexFibreOriginalLineCoefficient, hz]

theorem cutCoeff_of_supp {F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤} {j : 𝔛.ι}
    {g : ℂ → ℂ} {r : ℝ} (hr : r < 1 / 4) (hg : tsupport g ⊆ ball 0 r)
    (hF : ∀ z, complexFibreOriginalLineCoefficient 𝔛 F j z = g z) : cutCoeff F j = g := by
  funext z
  rw [cutCoeff, hF]
  by_cases h : g z = 0
  · rw [h, mul_zero]
  · have hz : z ∈ ball (0 : ℂ) r := hg (subset_tsupport _ h)
    rw [mem_ball, dist_zero_right] at hz
    rw [capζ_one (by linarith), Complex.ofReal_one, one_mul]

/-- **The restriction of the pair section is the pair.** -/
theorem capRestrSmooth_capPairSection : capRestrSmooth D Pt (capPairSection D Pt x hx) = x := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rw [capRestrSmooth_fst, equiv_capPairSection]
    exact cutCoeff_of_supp D.lt₁ hx.1 (coeff_capPairSmooth_fst D x hx)
  · rw [capRestrSmooth_snd, equiv_capPairSection]
    exact cutCoeff_of_supp D.lt₂ hx.2 (coeff_capPairSmooth_snd D x hx)

/-- The pair section is supported (coefficient and `∂̄`-coefficient) in the pulled-back disks. -/
theorem capPairSmooth_supp (i : 𝔛.ι) (z : ℂ) (h1 : z ∉ regionPull 𝔛 D.T.c₁.j (ball 0 r₁) i)
    (h2 : z ∉ regionPull 𝔛 D.T.c₂.j (ball 0 r₂) i) :
    complexFibreOriginalLineCoefficient 𝔛 (capPairSmooth D x hx) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient 𝔛 (capPairSmooth D x hx) i z = 0 := by
  have a1 := globalChartTest_supp 𝔛 D.T.c₁.j (diskTest (capPre_fst x) hx.1 D.lt₁ D.disk₁)
    (R := ball 0 r₁) hx.1 i z h1
  have a2 := globalChartTest_supp 𝔛 D.T.c₂.j (diskTest (capPre_snd x) hx.2 D.lt₂ D.disk₂)
    (R := ball 0 r₂) hx.2 i z h2
  refine ⟨?_, ?_⟩
  · rw [capPairSmooth, complexFibreOriginalLineCoefficient_add, a1.1, a2.1, add_zero]
  · rw [capPairSmooth, dbarCoeff_add', a1.2, a2.2, add_zero]

include hx in
theorem capγ_eq_zero_of_supp (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) : capγ hr₁ hr₂ x = 0 := by
  have hc : ∀ {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hg : ContDiff ℝ ∞ g)
      (hs : tsupport g ⊆ ball 0 r), capTrace hr g hg = 0 := by
    intro g r hr hg hs
    ext n
    rw [capTrace_apply]
    change (capFactor r n : ℂ) * circleCoeff r g n = 0
    have h0 : (fun θ : ℝ => g (cyl (Real.log r) θ)) = fun _ => 0 := by
      funext θ
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have := hs h
      rw [mem_ball, dist_zero_right, norm_cyl, Real.exp_log hr] at this
      exact lt_irrefl _ this
    rw [circleCoeff, h0, fourierCoeffOn_zero_fun, mul_zero]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (capγ hr₁ hr₂ x).fst = 0
    rw [capγ_fst, hc hr₁ _ hx.1]; rfl
  · change (capγ hr₁ hr₂ x).snd = 0
    rw [capγ_snd, hc hr₂ _ hx.2]; rfl

variable (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

theorem capCutRestr_capPairSection :
    capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt (capPairSection D Pt x hx)) =
      gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) x := by
  rw [graphRestr_apply (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂),
    capRestrSmooth_capPairSection]

theorem capPair_q_eq :
    (twoChartClosedForm Pt Ar Hm D.T).q (gReal Pt (capPairSection D Pt x hx))
        (gReal Pt (capPairSection D Pt x hx)) =
      gQ (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂)
        (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt (capPairSection D Pt x hx)))
        (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt (capPairSection D Pt x hx))) := by
  rw [capCutRestr_capPairSection, gQ_ΦV, capQ_b]
  refine Eq.trans (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ _) ?_
  conv_rhs => rw [← capRestrSmooth_capPairSection D Pt x hx]
  unfold capQb
  rw [capRestrSmooth_fst, capRestrSmooth_snd, wPair_dbar_cutCoeff _ D.disk₁ D.lt₁ D.wq₁,
    wPair_dbar_cutCoeff _ D.disk₂ D.lt₂ D.wq₂]
  refine (two_region_dbar_eq Pt Hm _ D.T.disj measurableSet_ball measurableSet_ball
    (ball_subset_target D.disk₁ D.lt₁) (ball_subset_target D.disk₂ D.lt₂) ?_).symm
  intro i z h1 h2
  rw [equiv_capPairSection]; exact (capPairSmooth_supp D x hx i z h1 h2).2

theorem capPair_m_eq :
    ‖(twoChartClosedForm Pt Ar Hm D.T).ι (gReal Pt (capPairSection D Pt x hx))‖ ^ 2 =
      gM (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂)
        (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt (capPairSection D Pt x hx)))
        (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt (capPairSection D Pt x hx))) := by
  rw [capCutRestr_capPairSection, gM_ΦV, capM_b]
  refine Eq.trans (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ _) ?_
  conv_rhs => rw [← capRestrSmooth_capPairSection D Pt x hx]
  unfold capMb
  rw [capRestrSmooth_fst, capRestrSmooth_snd, wPair_mass_cutCoeff _ D.lt₁ D.wm₁,
    wPair_mass_cutCoeff _ D.lt₂ D.wm₂]
  refine (two_region_scalar_eq Pt Ar Hm _ D.T.disj measurableSet_ball measurableSet_ball
    (ball_subset_target D.disk₁ D.lt₁) (ball_subset_target D.disk₂ D.lt₂) ?_).symm
  intro i z h1 h2
  rw [equiv_capPairSection]; exact (capPairSmooth_supp D x hx i z h1 h2).1

include hr₁ hr₂ in
theorem capPair_γ_eq :
    (twoChartClosedForm Pt Ar Hm D.T).γ (gReal Pt (capPairSection D Pt x hx)) = 0 := by
  rw [← capγ_restr D Pt hr₁ hr₂, capRestrSmooth_capPairSection]
  exact capγ_eq_zero_of_supp x hx hr₁ hr₂

/-- **The pair section has no outside part.** -/
theorem restrOutRestr_capPairSection :
    restrOutRestr (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂)
      (gReal Pt (capPairSection D Pt x hx)) = 0 :=
  outRestr_eq_zero_of _ _ _ _ _ (capPair_q_eq D Pt x hx hcq hnq hcm hnm hr₁ hr₂)
    (capPair_m_eq D Pt x hx hcq hnq hcm hnm hr₁ hr₂) (capPair_γ_eq D Pt x hx hr₁ hr₂)

/-- **`hDa` from the local density of the cap pair**, for every capped two-chart cut. -/
theorem modelDense_of_local (h : CapLocalDense hcq hnq hcm hnm hr₁ hr₂) :
    ModelDense (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂) := by
  intro w hw
  refine closure_mono ?_ (h w hw)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨gReal Pt (capPairSection D Pt x hx),
    restrOutRestr_capPairSection D Pt x hx hcq hnq hcm hnm hr₁ hr₂,
    capCutRestr_capPairSection D Pt x hx hcq hnq hcm hnm hr₁ hr₂⟩

end Section

/-! ### `hδ` with the local cap density -/

section Hδ

open ArithCoh.Jorgenson.Gluing.DirichletCancel ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Gluing.DirichletConcrete ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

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

/-- **`hδ` for two NS fibres and their matched capped bases, with the model density `hDa` of
both bases replaced by the single local statement** `CapLocalDense` for the matched weights
(independent of the surfaces). Residual inputs: `hloc`, the outside densities `hDo₁`, `hDo₀`,
the capped spectral inputs and the exterior isometries. -/
theorem hδ_nsFibres_matched_local {s : ℝ} (hs : 0 < s)
    (Sf₁ : KreinSpectralInputs (nsForm B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂)
      s hs)
    (Sf₀ : KreinSpectralInputs (nsForm B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂)
      s hs)
    (hloc : CapLocalDense (continuous_matchedWq L) (matchedWq_nonneg L) (continuous_matchedWm L)
      (matchedWm_nonneg L) (pos_of_matched L k₁) (pos_of_matched L k₂))
    (hDo₁ : OutsideDense
      (matchedCapRestrData B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁))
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
  hδ_nsFibres_matched B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ Pc₁
    B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ Pc₀ h₁₁ h₁₀ h₁₂ h₂ L k₁ k₁' k₂ k₂' hs Sf₁ Sf₀
    (modelDense_of_local _ Pc₁ _ _ _ _ _ _ hloc) hDo₁
    (modelDense_of_local _ Pc₀ _ _ _ _ _ _ hloc) hDo₀ Sc₁ Sc₀ IX₁ IX₀

end Hδ

end ArithCoh.Jorgenson.Gluing.CappedSplit
