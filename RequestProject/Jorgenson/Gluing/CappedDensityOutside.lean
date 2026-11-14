module

public import RequestProject.Jorgenson.Gluing.CappedDensityCollar

/-!
# Capped density, part 5: the outside density `hDo` of a capped two-chart cut (T5, capped side)

**`capOutsideDense`**: `OutsideDense (capRestrData D Pt …)` for **every** capped two-chart cut
`D : CapCut Ar Hm wq wm r₁ r₂` (any surface, partition, weights). With `capLocalDense` this
removes both density hypotheses of the capped splitting (`CappedDensitySplit`).

Route (the capped analogue of `nsOut_hDo_of_mod`, through `outside_density_of_mod`): for a smooth
section `f` and `ε > 0`,

* in each marked disk, the cut-off chart coefficient `Fᵢ = cutCoeff f jᵢ` is modified on the
  collar `rᵢ ≤ |z| ≤ Rᵢ = (rᵢ + ¼)/2` into `Hᵢ` (`exists_collar_approx`): `Hᵢ = Fᵢ` near
  `|z| ≤ rᵢ`, `Hᵢ` supported in `|z| < Rᵢ`, collar energy `≤ (Cᵢ ‖capTrace rᵢ Fᵢ‖ + ε/2)²`;
* `s = pairSecR (H₁, H₂)` is the global section `T_{j₁} H₁ + T_{j₂} H₂`; `g = f − s` has zero model
  restriction (`graphRestr_sub_pairSecR_eq_zero`: its cap-pair coefficients vanish near the
  closed disks), and `‖ρo g − ρo f‖ = ‖ρo s‖`, whose square is the collar energy of `(H₁, H₂)`
  plus `‖γ f‖²` (`norm_sq_outRestr_pairSecR_le`, the sphere `|z| = rᵢ` being null).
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

/-! ### Vanishing and collar integrals on the chart -/

section Chart

theorem wPair_sub_le_ann {w : ℂ → ℝ} (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) {u : ℂ → ℂ}
    (hu : Continuous u) {r R : ℝ} (hrR : r ≤ R) :
    wPair w R u u - wPair w r u u ≤
      ∫ z, (annRegion r R).indicator (fun z => w z * ‖u z‖ ^ 2) z := by
  have hφc : Continuous fun z => w z * ‖u z‖ ^ 2 := hw.mul (hu.norm.pow 2)
  have hφ0 : ∀ z, 0 ≤ w z * ‖u z‖ ^ 2 := fun z => mul_nonneg (hw0 z) (sq_nonneg _)
  have hI : ∀ S : Set ℂ, MeasurableSet S → S ⊆ closedBall 0 R →
      Integrable (S.indicator fun z => w z * ‖u z‖ ^ 2) := fun S hS hSR =>
    ((hφc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      hSR).integrable_indicator hS
  have hbr : ball (0 : ℂ) r ⊆ closedBall 0 R := ball_subset_closedBall.trans
    (closedBall_subset_closedBall hrR)
  have hsr : sphere (0 : ℂ) r ⊆ closedBall 0 R := sphere_subset_closedBall.trans
    (closedBall_subset_closedBall hrR)
  rw [wPair_self, wPair_self, ← integral_indicator measurableSet_ball,
    ← integral_indicator measurableSet_ball]
  have hsph : ∫ z, (sphere (0 : ℂ) r).indicator (fun z => w z * ‖u z‖ ^ 2) z = 0 := by
    rw [integral_indicator isClosed_sphere.measurableSet,
      Measure.restrict_eq_zero.mpr (Measure.addHaar_sphere volume (0 : ℂ) r), integral_zero_measure]
  have hle : ∫ z, (ball (0 : ℂ) R).indicator (fun z => w z * ‖u z‖ ^ 2) z ≤
      ∫ z, (((ball (0 : ℂ) r).indicator fun z => w z * ‖u z‖ ^ 2) +
        ((annRegion r R).indicator fun z => w z * ‖u z‖ ^ 2) +
        ((sphere (0 : ℂ) r).indicator fun z => w z * ‖u z‖ ^ 2)) z := by
    refine integral_mono (hI _ measurableSet_ball ball_subset_closedBall)
      (((hI _ measurableSet_ball hbr).add (hI _ (measurableSet_annRegion r R)
        (annRegion_subset_closedBall r R))).add (hI _ isClosed_sphere.measurableSet hsr))
      fun z => ?_
    have n1 := indicator_nonneg (fun z _ => hφ0 z) (s := ball (0 : ℂ) r) z
    have n2 := indicator_nonneg (fun z _ => hφ0 z) (s := annRegion r R) z
    have n3 := indicator_nonneg (fun z _ => hφ0 z) (s := sphere (0 : ℂ) r) z
    simp only [Pi.add_apply]
    by_cases hz : z ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem hz]
      rcases lt_trichotomy ‖z‖ r with h | h | h
      · rw [indicator_of_mem (show z ∈ ball (0 : ℂ) r by rwa [mem_ball, dist_zero_right])]
        linarith
      · rw [indicator_of_mem (show z ∈ sphere (0 : ℂ) r by rwa [mem_sphere, dist_zero_right])]
        linarith
      · have hzR : ‖z‖ ≤ R := by rw [mem_ball, dist_zero_right] at hz; exact hz.le
        rw [indicator_of_mem (show z ∈ annRegion r R from ⟨h, hzR⟩)]
        linarith
    · rw [indicator_of_notMem hz]; linarith
  rw [integral_add' ((hI _ measurableSet_ball hbr).add (hI _ (measurableSet_annRegion r R)
      (annRegion_subset_closedBall r R))) (hI _ isClosed_sphere.measurableSet hsr),
    integral_add' (hI _ measurableSet_ball hbr) (hI _ (measurableSet_annRegion r R)
      (annRegion_subset_closedBall r R)), hsph] at hle
  linarith

theorem localDbar_eq_zero_of_vanish {g : ℂ → ℂ} {ρ : ℝ} (h0 : ∀ z, ‖z‖ < ρ → g z = 0) {z : ℂ}
    (hz : ‖z‖ < ρ) : localDbar g z = 0 := by
  refine localDbar_eq_zero_of_eventually ?_
  filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) ρ by
    rwa [mem_ball, dist_zero_right])] with y hy
  exact h0 y (by rwa [mem_ball, dist_zero_right] at hy)

theorem wPair_eq_zero_of_vanish {w : ℂ → ℝ} {r : ℝ} {u : ℂ → ℂ} (h0 : ∀ z, ‖z‖ < r → u z = 0) :
    wPair w r u u = 0 := by
  unfold wPair
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  rw [mem_ball, dist_zero_right] at hz
  rw [h0 z hz, inner_zero_left, mul_zero]

theorem capTrace_eq_zero_of_vanish {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) {g : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (h0 : ∀ z, ‖z‖ < ρ → g z = 0) : capTrace hr g hg = 0 := by
  refine lp.ext (funext fun n => ?_)
  change capCoord r g n = 0
  rw [capCoord, circleCoeff_congr (G := fun _ => 0)
    (fun θ => h0 _ (by rw [norm_cyl_log hr θ]; exact hrρ)) n]
  simp [circleCoeff, fourierCoeffOn_zero_fun]

theorem capTrace_eq_of_eq_near {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) {g g' : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') (h : ∀ z, ‖z‖ < ρ → g z = g' z) :
    capTrace hr g hg = capTrace hr g' hg' := by
  refine lp.ext (funext fun n => ?_)
  change capCoord r g n = capCoord r g' n
  unfold capCoord
  rw [circleCoeff_congr (G := g') (fun θ => h _ (by rw [norm_cyl_log hr θ]; exact hrρ)) n]

variable {wq wm : ℂ → ℝ} (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

theorem capγ_eq_of_eq_near (x y : capPre) {ρ₁ ρ₂ : ℝ} (h₁ : r₁ < ρ₁) (h₂ : r₂ < ρ₂)
    (hx₁ : ∀ z, ‖z‖ < ρ₁ → x.1.1 z = y.1.1 z) (hx₂ : ∀ z, ‖z‖ < ρ₂ → x.1.2 z = y.1.2 z) :
    capγ hr₁ hr₂ x = capγ hr₁ hr₂ y := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (capγ hr₁ hr₂ x).fst = (capγ hr₁ hr₂ y).fst
    rw [capγ_fst, capγ_fst, capTrace_eq_of_eq_near hr₁ h₁ _ _ hx₁]
  · change (capγ hr₁ hr₂ x).snd = (capγ hr₁ hr₂ y).snd
    rw [capγ_snd, capγ_snd, capTrace_eq_of_eq_near hr₂ h₂ _ _ hx₂]

/-- **A cap-pair element vanishing near both closed disks is zero in `capV`.** -/
theorem gΦV_eq_zero_of_vanish (y : capPre) {ρ₁ ρ₂ : ℝ} (h₁ : r₁ < ρ₁) (h₂ : r₂ < ρ₂)
    (hy₁ : ∀ z, ‖z‖ < ρ₁ → y.1.1 z = 0) (hy₂ : ∀ z, ‖z‖ < ρ₂ → y.1.2 z = 0) :
    gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) y = 0 := by
  have hγ : capγ hr₁ hr₂ y = 0 := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (capγ hr₁ hr₂ y).fst = 0
      rw [capγ_fst, capTrace_eq_zero_of_vanish hr₁ h₁ _ hy₁]; rfl
    · change (capγ hr₁ hr₂ y).snd = 0
      rw [capγ_snd, capTrace_eq_zero_of_vanish hr₂ h₂ _ hy₂]; rfl
  have hn := norm_sq_gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) y
  rw [capQ_b, capM_b, hγ, norm_zero] at hn
  unfold capQb capMb at hn
  rw [wPair_eq_zero_of_vanish (fun z hz => localDbar_eq_zero_of_vanish hy₁ (hz.trans h₁)),
    wPair_eq_zero_of_vanish (fun z hz => localDbar_eq_zero_of_vanish hy₂ (hz.trans h₂)),
    wPair_eq_zero_of_vanish (fun z hz => hy₁ z (hz.trans h₁)),
    wPair_eq_zero_of_vanish (fun z hz => hy₂ z (hz.trans h₂))] at hn
  have : ‖gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) y‖ ^ 2 = 0 := by
    rw [hn]; ring
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

end Chart

section Generic

variable {M B W V H : Type*} [AddCommGroup M] [Module ℝ M]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {qP mP : PosForm M} {γ : M →ₗ[ℝ] B} {F : ClosedForm V B H} {g : W →ₗ[ℝ] V}
  {r : W →ₗ[ℝ] M}

theorem restrKerForm_q_gΦV (hR : RestrData qP mP γ F g r) (x y : M) :
    (restrKerForm hR).q (gΦV qP mP γ x) (gΦV qP mP γ y) = qP.b x y := gQ_ΦV qP mP γ x y

theorem restrKerForm_m_gΦV (hR : RestrData qP mP γ F g r) (x y : M) :
    (restrKerForm hR).m (gΦV qP mP γ x) (gΦV qP mP γ y) = mP.b x y := gM_ΦV qP mP γ x y

theorem norm_sq_restrOutRestr_graph (hR : RestrData qP mP γ F g r) (w : W) :
    ‖restrOutRestr hR (g w)‖ ^ 2 = (F.q (g w) (g w) - qP.b (r w) (r w)) +
      (‖F.ι (g w)‖ ^ 2 - mP.b (r w) (r w)) + ‖F.γ (g w)‖ ^ 2 := by
  change ‖outΦ _ _ _ _ _ (g w)‖ ^ 2 = _
  rw [norm_sq_outΦ, graphRestr_apply hR, restrKerForm_q_gΦV hR, restrKerForm_m_gΦV hR]

theorem outside_density_of_mod' {Va : Type*} [NormedAddCommGroup Va] [InnerProductSpace ℝ Va]
    [CompleteSpace Va] (F : ClosedForm V B H) (Fa : KerClosedForm Va B) (ρa : V →L[ℝ] Va)
    (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u) (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2)
    (G : W →ₗ[ℝ] V) (hG : DenseRange G) (Good : W → Prop) {C : ℝ} (hC : 0 ≤ C)
    (hMod : ∀ f ε, 0 < ε → ∃ s, Good (f - s) ∧
      ‖outRestr F Fa ρa hq hm (G s)‖ ≤ C * ‖F.γ (G f)‖ + ε)
    (w : OutV F Fa ρa hq hm) (hw : outγV F Fa ρa hq hm w = 0) :
    w ∈ closure {x | ∃ g, Good g ∧ outRestr F Fa ρa hq hm (G g) = x} :=
  outside_density_of_mod F Fa ρa hq hm G hG Good hC (fun f ε hε =>
    (hMod f ε hε).elim fun s hs => ⟨f - s, hs.1, by
      rw [map_sub, map_sub, sub_sub_cancel_left, norm_neg]; exact hs.2⟩) w hw

theorem norm_map_sub_sub {O : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O]
    (ρ : V →L[ℝ] O) (G : W →ₗ[ℝ] V) (f s : W) : ‖ρ (G (f - s)) - ρ (G f)‖ = ‖ρ (G s)‖ := by
  rw [map_sub, map_sub, sub_sub_cancel_left, norm_neg]

end Generic

/-! ### The pair section with collar radii -/

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

section Pair

variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  {wq wm : ℂ → ℝ} {r₁ r₂ : ℝ} (D : CapCut Ar Hm wq wm r₁ r₂)
  (Pt : ComplexFibreFiniteFramePartition 𝔛)
  {R₁ R₂ : ℝ} (hR₁ : R₁ < 1 / 4) (hR₂ : R₂ < 1 / 4) (x : capPre) (hx : x ∈ capSupp R₁ R₂)

/-- The global section `T_{j₁} g₁ + T_{j₂} g₂` of a pair supported in `|z| < Rᵢ`. -/
def pairSmoothR : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  complexFibreGlobalChartTestSection 𝔛 D.T.c₁.j (diskTest (capPre_fst x) hx.1 hR₁ D.disk₁) +
    complexFibreGlobalChartTestSection 𝔛 D.T.c₂.j (diskTest (capPre_snd x) hx.2 hR₂ D.disk₂)

theorem coeff_pairSmoothR_fst (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (pairSmoothR D hR₁ hR₂ x hx) D.T.c₁.j z = x.1.1 z := by
  classical
  rw [pairSmoothR, complexFibreOriginalLineCoefficient_add,
    complexFibreOriginalLineCoefficient_supportedChartTest_self, coe_diskTest]
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 D.T.c₁.j).target
  · rw [(globalChartTest_supp 𝔛 D.T.c₂.j _ (subset_univ _) D.T.c₁.j z
      (not_mem_regionPull_other D.T.disj univ z hz)).1, add_zero]
  · simp [complexFibreOriginalLineCoefficient, hz]

theorem coeff_pairSmoothR_snd (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (pairSmoothR D hR₁ hR₂ x hx) D.T.c₂.j z = x.1.2 z := by
  classical
  rw [pairSmoothR, complexFibreOriginalLineCoefficient_add,
    complexFibreOriginalLineCoefficient_supportedChartTest_self, coe_diskTest]
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 D.T.c₂.j).target
  · rw [(globalChartTest_supp 𝔛 D.T.c₁.j _ (subset_univ _) D.T.c₂.j z
      (not_mem_regionPull_other D.T.disj.symm univ z hz)).1, zero_add]
  · simp [complexFibreOriginalLineCoefficient, hz]

theorem pairSmoothR_supp (i : 𝔛.ι) (z : ℂ) (h1 : z ∉ regionPull 𝔛 D.T.c₁.j (ball 0 R₁) i)
    (h2 : z ∉ regionPull 𝔛 D.T.c₂.j (ball 0 R₂) i) :
    complexFibreOriginalLineCoefficient 𝔛 (pairSmoothR D hR₁ hR₂ x hx) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient 𝔛 (pairSmoothR D hR₁ hR₂ x hx) i z = 0 := by
  have a1 := globalChartTest_supp 𝔛 D.T.c₁.j (diskTest (capPre_fst x) hx.1 hR₁ D.disk₁)
    (R := ball 0 R₁) hx.1 i z h1
  have a2 := globalChartTest_supp 𝔛 D.T.c₂.j (diskTest (capPre_snd x) hx.2 hR₂ D.disk₂)
    (R := ball 0 R₂) hx.2 i z h2
  refine ⟨?_, ?_⟩
  · rw [pairSmoothR, complexFibreOriginalLineCoefficient_add, a1.1, a2.1, add_zero]
  · rw [pairSmoothR, dbarCoeff_add', a1.2, a2.2, add_zero]

theorem cutCoeff_pairSmoothR_fst : cutCoeff (pairSmoothR D hR₁ hR₂ x hx) D.T.c₁.j = x.1.1 :=
  cutCoeff_of_supp hR₁ hx.1 (coeff_pairSmoothR_fst D hR₁ hR₂ x hx)

theorem cutCoeff_pairSmoothR_snd : cutCoeff (pairSmoothR D hR₁ hR₂ x hx) D.T.c₂.j = x.1.2 :=
  cutCoeff_of_supp hR₂ hx.2 (coeff_pairSmoothR_snd D hR₁ hR₂ x hx)

/-- The same section in the energy-section type. -/
def pairSecR : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm :=
  (complexFibreLineEnergySectionEquiv 𝔛 Pt Ar Hm).symm (pairSmoothR D hR₁ hR₂ x hx)

theorem equiv_pairSecR :
    complexFibreLineEnergySectionEquiv 𝔛 Pt Ar Hm (pairSecR D Pt hR₁ hR₂ x hx) =
      pairSmoothR D hR₁ hR₂ x hx := LinearEquiv.apply_symm_apply _ _

theorem capRestrSmooth_pairSecR : capRestrSmooth D Pt (pairSecR D Pt hR₁ hR₂ x hx) = x := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rw [capRestrSmooth_fst, equiv_pairSecR]; exact cutCoeff_pairSmoothR_fst D hR₁ hR₂ x hx
  · rw [capRestrSmooth_snd, equiv_pairSecR]; exact cutCoeff_pairSmoothR_snd D hR₁ hR₂ x hx

/-- **The total ∂̄-energy of the pair section** is the sum of the weighted disk energies. -/
theorem pairSecR_q_eq :
    (twoChartClosedForm Pt Ar Hm D.T).q (gReal Pt (pairSecR D Pt hR₁ hR₂ x hx))
        (gReal Pt (pairSecR D Pt hR₁ hR₂ x hx)) =
      wPair wq R₁ (localDbar x.1.1) (localDbar x.1.1) +
        wPair wq R₂ (localDbar x.1.2) (localDbar x.1.2) := by
  refine Eq.trans (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ _) ?_
  rw [equiv_pairSecR]
  have e1 : wPair wq R₁ (localDbar x.1.1) (localDbar x.1.1) = ∫ z, (ball (0 : ℂ) R₁).indicator
      (complexFibreLineDbarEnergyDensity 𝔛 Hm (pairSmoothR D hR₁ hR₂ x hx) D.T.c₁.j) z := by
    rw [← wPair_dbar_cutCoeff _ D.disk₁ hR₁ D.wq₁, cutCoeff_pairSmoothR_fst]
  have e2 : wPair wq R₂ (localDbar x.1.2) (localDbar x.1.2) = ∫ z, (ball (0 : ℂ) R₂).indicator
      (complexFibreLineDbarEnergyDensity 𝔛 Hm (pairSmoothR D hR₁ hR₂ x hx) D.T.c₂.j) z := by
    rw [← wPair_dbar_cutCoeff _ D.disk₂ hR₂ D.wq₂, cutCoeff_pairSmoothR_snd]
  rw [e1, e2]
  exact (two_region_dbar_eq Pt Hm _ D.T.disj measurableSet_ball measurableSet_ball
    (ball_subset_target D.disk₁ hR₁) (ball_subset_target D.disk₂ hR₂)
    fun i z h1 h2 => (pairSmoothR_supp D hR₁ hR₂ x hx i z h1 h2).2).symm

/-- **The total mass of the pair section** is the sum of the weighted disk masses. -/
theorem pairSecR_m_eq :
    ‖(twoChartClosedForm Pt Ar Hm D.T).ι (gReal Pt (pairSecR D Pt hR₁ hR₂ x hx))‖ ^ 2 =
      wPair wm R₁ x.1.1 x.1.1 + wPair wm R₂ x.1.2 x.1.2 := by
  refine Eq.trans (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ _) ?_
  rw [equiv_pairSecR]
  have e1 : wPair wm R₁ x.1.1 x.1.1 = ∫ z, (ball (0 : ℂ) R₁).indicator
      (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm (pairSmoothR D hR₁ hR₂ x hx) D.T.c₁.j) z := by
    rw [← wPair_mass_cutCoeff _ hR₁ D.wm₁, cutCoeff_pairSmoothR_fst]
  have e2 : wPair wm R₂ x.1.2 x.1.2 = ∫ z, (ball (0 : ℂ) R₂).indicator
      (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm (pairSmoothR D hR₁ hR₂ x hx) D.T.c₂.j) z := by
    rw [← wPair_mass_cutCoeff _ hR₂ D.wm₂, cutCoeff_pairSmoothR_snd]
  rw [e1, e2]
  exact (two_region_scalar_eq Pt Ar Hm _ D.T.disj measurableSet_ball measurableSet_ball
    (ball_subset_target D.disk₁ hR₁) (ball_subset_target D.disk₂ hR₂)
    fun i z h1 h2 => (pairSmoothR_supp D hR₁ hR₂ x hx i z h1 h2).1).symm

variable (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

/-- **The outside energy of the pair section** is its collar energy plus `‖γ‖²`. -/
theorem norm_sq_outRestr_pairSecR_le (h₁ : r₁ ≤ R₁) (h₂ : r₂ ≤ R₂) :
    ‖restrOutRestr (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂)
        (gReal Pt (pairSecR D Pt hR₁ hR₂ x hx))‖ ^ 2 ≤
      ((∫ z, (annRegion r₁ R₁).indicator (fun z => wq z * ‖localDbar x.1.1 z‖ ^ 2) z) +
          ∫ z, (annRegion r₁ R₁).indicator (fun z => wm z * ‖x.1.1 z‖ ^ 2) z) +
        ((∫ z, (annRegion r₂ R₂).indicator (fun z => wq z * ‖localDbar x.1.2 z‖ ^ 2) z) +
          ∫ z, (annRegion r₂ R₂).indicator (fun z => wm z * ‖x.1.2 z‖ ^ 2) z) +
        ‖capγ hr₁ hr₂ x‖ ^ 2 := by
  rw [norm_sq_restrOutRestr_graph (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂),
    capRestrSmooth_pairSecR, pairSecR_q_eq, pairSecR_m_eq, ← capγ_restr D Pt hr₁ hr₂,
    capRestrSmooth_pairSecR, capQ_b, capM_b]
  unfold capQb capMb
  have a1 := wPair_sub_le_ann hcq hnq (continuous_localDbar (capPre_fst x)) h₁
  have a2 := wPair_sub_le_ann hcq hnq (continuous_localDbar (capPre_snd x)) h₂
  have a3 := wPair_sub_le_ann hcm hnm (capPre_fst x).continuous h₁
  have a4 := wPair_sub_le_ann hcm hnm (capPre_snd x).continuous h₂
  linarith

end Pair

/-! ### The trace-small modification and `hDo` -/

section Mod

variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  {wq wm : ℂ → ℝ} {r₁ r₂ : ℝ} (D : CapCut Ar Hm wq wm r₁ r₂)
  (Pt : ComplexFibreFiniteFramePartition 𝔛)
  (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

/-- **`f − s` has zero model restriction** when the pair `(H₁, H₂)` of `s` agrees with the cut-off
coefficients of `f` near the closed disks. -/
theorem graphRestr_sub_pairSecR_eq_zero (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    {R₁ R₂ : ℝ} (hR₁ : R₁ < 1 / 4) (hR₂ : R₂ < 1 / 4) (x : capPre) (hx : x ∈ capSupp R₁ R₂)
    {ρ₁ ρ₂ : ℝ} (h₁ : r₁ < ρ₁) (h₂ : r₂ < ρ₂)
    (hx₁ : ∀ z, ‖z‖ < ρ₁ → x.1.1 z = (capRestrSmooth D Pt f : capPre).1.1 z)
    (hx₂ : ∀ z, ‖z‖ < ρ₂ → x.1.2 z = (capRestrSmooth D Pt f : capPre).1.2 z) :
    graphRestr (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (gReal Pt)
        (capRestrSmooth D Pt) (gReal Pt (f - pairSecR D Pt hR₁ hR₂ x hx)) = 0 := by
  rw [graphRestr_apply (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂), map_sub,
    capRestrSmooth_pairSecR]
  refine gΦV_eq_zero_of_vanish hcq hnq hcm hnm hr₁ hr₂ _ h₁ h₂ (fun z hz => ?_) fun z hz => ?_
  · change (capRestrSmooth D Pt f : capPre).1.1 z - x.1.1 z = 0
    rw [hx₁ z hz, sub_self]
  · change (capRestrSmooth D Pt f : capPre).1.2 z - x.1.2 z = 0
    rw [hx₂ z hz, sub_self]

theorem sum_sq_le_sq_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

theorem mod_arith {C₁ C₂ ε N γf g a₁ a₂ A₁ B₁ A₂ B₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hε : 0 < ε) (hN : 0 ≤ N) (hb : N ^ 2 ≤ (A₁ + B₁) + (A₂ + B₂) + g ^ 2)
    (hE₁ : A₁ + B₁ ≤ (C₁ * a₁ + ε / 2) ^ 2) (hE₂ : A₂ + B₂ ≤ (C₂ * a₂ + ε / 2) ^ 2)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (t₁ : a₁ ≤ γf) (t₂ : a₂ ≤ γf) (hg : g = γf) :
    N ≤ (C₁ + C₂ + 1) * γf + ε := by
  subst hg
  have hγ0 : 0 ≤ g := ha₁.trans t₁
  have e₁ : (C₁ * a₁ + ε / 2) ^ 2 ≤ (C₁ * g + ε / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have e₂ : (C₂ * a₂ + ε / 2) ^ 2 ≤ (C₂ * g + ε / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h3 := sum_sq_le_sq_sum (a := C₁ * g + ε / 2) (b := C₂ * g + ε / 2) (c := g)
    (by positivity) (by positivity) hγ0
  have hsq : N ^ 2 ≤ ((C₁ + C₂ + 1) * g + ε) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ hN (by positivity) two_ne_zero).1 hsq

/-- **The bound of one modification step.** -/
theorem mod_bound (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    {R₁ R₂ : ℝ} (hR₁ : R₁ < 1 / 4) (hR₂ : R₂ < 1 / 4) (hrR₁ : r₁ ≤ R₁) (hrR₂ : r₂ ≤ R₂)
    (x : capPre) (hx : x ∈ capSupp R₁ R₂) {ρ₁ ρ₂ : ℝ} (hρ₁ : r₁ < ρ₁) (hρ₂ : r₂ < ρ₂)
    (hx₁ : ∀ z, ‖z‖ < ρ₁ → x.1.1 z = (capRestrSmooth D Pt f : capPre).1.1 z)
    (hx₂ : ∀ z, ‖z‖ < ρ₂ → x.1.2 z = (capRestrSmooth D Pt f : capPre).1.2 z)
    {C₁ C₂ ε : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε : 0 < ε)
    (hE₁ : (∫ z, (annRegion r₁ R₁).indicator (fun z => wq z * ‖localDbar x.1.1 z‖ ^ 2) z) +
        ∫ z, (annRegion r₁ R₁).indicator (fun z => wm z * ‖x.1.1 z‖ ^ 2) z ≤
      (C₁ * ‖capTrace hr₁ (capRestrSmooth D Pt f : capPre).1.1
        (capPre_fst (capRestrSmooth D Pt f))‖ + ε / 2) ^ 2)
    (hE₂ : (∫ z, (annRegion r₂ R₂).indicator (fun z => wq z * ‖localDbar x.1.2 z‖ ^ 2) z) +
        ∫ z, (annRegion r₂ R₂).indicator (fun z => wm z * ‖x.1.2 z‖ ^ 2) z ≤
      (C₂ * ‖capTrace hr₂ (capRestrSmooth D Pt f : capPre).1.2
        (capPre_snd (capRestrSmooth D Pt f))‖ + ε / 2) ^ 2) :
    ‖restrOutRestr (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂)
          (gReal Pt (pairSecR D Pt hR₁ hR₂ x hx))‖ ≤
      (C₁ + C₂ + 1) * ‖(twoChartClosedForm Pt Ar Hm D.T).γ (gReal Pt f)‖ + ε := by
  have hγy : ‖capγ hr₁ hr₂ (capRestrSmooth D Pt f)‖ =
      ‖(twoChartClosedForm Pt Ar Hm D.T).γ (gReal Pt f)‖ := by rw [capγ_restr]
  have hγx := capγ_eq_of_eq_near hr₁ hr₂ x _ hρ₁ hρ₂ hx₁ hx₂
  have hγ' : ‖capγ hr₁ hr₂ x‖ = ‖(twoChartClosedForm Pt Ar Hm D.T).γ (gReal Pt f)‖ := by
    rw [hγx]; exact hγy
  have hb := norm_sq_outRestr_pairSecR_le D Pt hR₁ hR₂ x hx hcq hnq hcm hnm hr₁ hr₂ hrR₁ hrR₂
  have t₁ := (norm_capTrace_fst_le hr₁ hr₂ (capRestrSmooth D Pt f)).trans hγy.le
  have t₂ := (norm_capTrace_snd_le hr₁ hr₂ (capRestrSmooth D Pt f)).trans hγy.le
  exact mod_arith hC₁ hC₂ hε (norm_nonneg _) hb hE₁ hE₂ (norm_nonneg _) (norm_nonneg _) t₁ t₂ hγ'

/-- **One modification step** from the two collar modifications. -/
theorem mod_step (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)
    {R₁ R₂ : ℝ} (hR₁ : R₁ < 1 / 4) (hR₂ : R₂ < 1 / 4) (hrR₁ : r₁ ≤ R₁) (hrR₂ : r₂ ≤ R₂)
    {K₁ K₂ : ℂ → ℂ} (hK₁s : ContDiff ℝ ∞ K₁) (hK₂s : ContDiff ℝ ∞ K₂)
    {ρ₁ ρ₂ ρ₁' ρ₂' : ℝ} (hρ₁ : r₁ < ρ₁) (hρ₂ : r₂ < ρ₂)
    (hx₁ : ∀ z, ‖z‖ < ρ₁ → K₁ z = (capRestrSmooth D Pt f : capPre).1.1 z)
    (hx₂ : ∀ z, ‖z‖ < ρ₂ → K₂ z = (capRestrSmooth D Pt f : capPre).1.2 z)
    (hρ₁' : ρ₁' < R₁) (hρ₂' : ρ₂' < R₂) (hv₁ : ∀ z, ρ₁' ≤ ‖z‖ → K₁ z = 0)
    (hv₂ : ∀ z, ρ₂' ≤ ‖z‖ → K₂ z = 0)
    {C₁ C₂ ε : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε : 0 < ε)
    (hE₁ : (∫ z, (annRegion r₁ R₁).indicator (fun z => wq z * ‖localDbar K₁ z‖ ^ 2) z) +
        ∫ z, (annRegion r₁ R₁).indicator (fun z => wm z * ‖K₁ z‖ ^ 2) z ≤
      (C₁ * ‖capTrace hr₁ (capRestrSmooth D Pt f : capPre).1.1
        (capPre_fst (capRestrSmooth D Pt f))‖ + ε / 2) ^ 2)
    (hE₂ : (∫ z, (annRegion r₂ R₂).indicator (fun z => wq z * ‖localDbar K₂ z‖ ^ 2) z) +
        ∫ z, (annRegion r₂ R₂).indicator (fun z => wm z * ‖K₂ z‖ ^ 2) z ≤
      (C₂ * ‖capTrace hr₂ (capRestrSmooth D Pt f : capPre).1.2
        (capPre_snd (capRestrSmooth D Pt f))‖ + ε / 2) ^ 2) :
    ∃ s : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm,
      graphRestr (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (gReal Pt)
          (capRestrSmooth D Pt) (gReal Pt (f - s)) = 0 ∧
      ‖restrOutRestr (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂) (gReal Pt s)‖ ≤
        (C₁ + C₂ + 1) * ‖(twoChartClosedForm Pt Ar Hm D.T).γ (gReal Pt f)‖ + ε :=
  have hx : (⟨(K₁, K₂), hK₁s, hK₂s⟩ : capPre) ∈ capSupp R₁ R₂ :=
    ⟨tsupport_subset_ball_of hρ₁' hv₁, tsupport_subset_ball_of hρ₂' hv₂⟩
  ⟨_, graphRestr_sub_pairSecR_eq_zero D Pt hcq hnq hcm hnm hr₁ hr₂ f hR₁ hR₂ _ hx hρ₁ hρ₂
      hx₁ hx₂,
    mod_bound D Pt hcq hnq hcm hnm hr₁ hr₂ f hR₁ hR₂ hrR₁ hrR₂ _ hx hρ₁ hρ₂ hx₁ hx₂
      hC₁ hC₂ hε hE₁ hE₂⟩

/-- **The trace-small modification property** of a capped two-chart cut. -/
theorem exists_outside_mod :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm) (ε : ℝ), 0 < ε →
      ∃ s : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm,
        graphRestr (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (gReal Pt)
            (capRestrSmooth D Pt) (gReal Pt (f - s)) = 0 ∧
        ‖restrOutRestr (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂) (gReal Pt s)‖ ≤
          C * ‖(twoChartClosedForm Pt Ar Hm D.T).γ (gReal Pt f)‖ + ε := by
  have hR₁ : (r₁ + 1 / 4) / 2 < 1 / 4 := by linarith [D.lt₁]
  have hR₂ : (r₂ + 1 / 4) / 2 < 1 / 4 := by linarith [D.lt₂]
  have hrR₁ : r₁ < (r₁ + 1 / 4) / 2 := by linarith [D.lt₁]
  have hrR₂ : r₂ < (r₂ + 1 / 4) / 2 := by linarith [D.lt₂]
  have hR₁1 : (r₁ + 1 / 4) / 2 ≤ 1 := by linarith
  have hR₂1 : (r₂ + 1 / 4) / 2 ≤ 1 := by linarith
  have E₁ := exists_collar_approx hcq hcm hr₁ hrR₁ hR₁1
  have E₂ := exists_collar_approx hcq hcm hr₂ hrR₂ hR₂1
  obtain ⟨C₁, hE₁⟩ := E₁
  obtain ⟨C₂, hE₂⟩ := E₂
  have hC₁ := hE₁.1
  have hC₂ := hE₂.1
  have hC : 0 ≤ C₁ + C₂ + 1 := by linarith
  refine ⟨C₁ + C₂ + 1, hC, ?_⟩
  intro f ε hε
  exact (hE₁.2 _ (capPre_fst (capRestrSmooth D Pt f)) (ε / 2) (half_pos hε)).elim
    fun K₁ hT₁ => (hE₂.2 _ (capPre_snd (capRestrSmooth D Pt f)) (ε / 2) (half_pos hε)).elim
    fun K₂ hT₂ => hT₁.2.1.elim fun ρ₁ hρ₁ => hT₂.2.1.elim fun ρ₂ hρ₂ =>
    hT₁.2.2.1.elim fun ρ₁' hρ₁' => hT₂.2.2.1.elim fun ρ₂' hρ₂' =>
    mod_step D Pt hcq hnq hcm hnm hr₁ hr₂ f hR₁ hR₂ hrR₁.le hrR₂.le hT₁.1 hT₂.1 hρ₁.1 hρ₂.1
      hρ₁.2 hρ₂.2 hρ₁'.1 hρ₂'.1 hρ₁'.2 hρ₂'.2 hC₁ hC₂ hε hT₁.2.2.2 hT₂.2.2.2

/-- **The outside density `hDo` of every capped two-chart cut.** -/
theorem capOutsideDense : OutsideDense (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂) :=
  fun w hw => (exists_outside_mod D Pt hcq hnq hcm hnm hr₁ hr₂).elim fun _ hCM =>
    have h := (outside_density_of_mod' (twoChartClosedForm Pt Ar Hm D.T)
        (restrKerForm (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂))
        (graphRestr (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (gReal Pt)
          (capRestrSmooth D Pt))
        (restrKerForm_q_le (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂))
        (restrKerForm_m_le (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂)) (gReal Pt)
        (gReal_denseRange Pt)
        (fun g => graphRestr (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (gReal Pt)
          (capRestrSmooth D Pt) (gReal Pt g) = 0) hCM.1 hCM.2 w hw)
    closure_mono (fun _ hx => hx.elim fun g hg => ⟨gReal Pt g, hg.1, hg.2⟩) h

end Mod

end ArithCoh.Jorgenson.Gluing.CappedSplit
