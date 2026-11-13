module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferReverse
public import RequestProject.Jorgenson.Gluing.CappedSplitLocal

/-!
# The exterior transfer, part 14: density of the outside image (`dense`) (T5/T6)

* `restrOutRestr_eq_zero_of_ev` (any capped two-chart cut): a smooth section whose coefficients
  vanish near every point outside the two pulled-back cap disks has no outside restriction (no
  energy outside the disks, zero traces).
* `transfer_revSection_ev`: `E (revSection g) = g` near every point outside the cap disks
  (`|u| < ρ₂`, `|w| < |τ|/ρ₁`).
* **`transfer_dense`**: the outside restrictions of `E f` are dense (they contain those of all
  smooth capped sections, which are dense).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean (localDbar)
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedSplit
open ArithCoh.Jorgenson.Gluing.CappedHS ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

/-! ### Generic: sections supported in the cap disks have no outside part -/

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  {wq wm : ℂ → ℝ} {r₁ r₂ : ℝ} (D : CapCut Ar Hm wq wm r₁ r₂)
  (Pt : ComplexFibreFiniteFramePartition 𝔛)
  (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
  (h : ComplexFibreLineEnergySection 𝔛 Pt Ar Hm)

/-- Vanishing near every point outside the two pulled-back cap disks. -/
def VanishOff : Prop :=
  ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
    z ∉ regionPull 𝔛 D.T.c₁.j (ball 0 r₁) i → z ∉ regionPull 𝔛 D.T.c₂.j (ball 0 r₂) i →
      complexFibreOriginalLineCoefficient 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _ h) i
        =ᶠ[𝓝 z] fun _ => 0

variable {D Pt h}

theorem coeff_zero_of_vanishOff (hv : VanishOff D Pt h) (i : 𝔛.ι) (z : ℂ)
    (h1 : z ∉ regionPull 𝔛 D.T.c₁.j (ball 0 r₁) i) (h2 : z ∉ regionPull 𝔛 D.T.c₂.j (ball 0 r₂) i) :
    complexFibreOriginalLineCoefficient 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _ h) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient 𝔛 (complexFibreLineEnergySectionEquiv _ _ _ _ h) i z
        = 0 := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · have hev := hv i z hz h1 h2
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [dbarCoeff_eq_localDbar _ i hz, localDbar_congr_ev hev]
    simp [localDbar]
  · exact ⟨by simp [complexFibreOriginalLineCoefficient, hz],
      by simp [complexFibreOriginalLineDbarCoefficient, hz]⟩

theorem vanishOff_q (hv : VanishOff D Pt h) :
    (twoChartClosedForm Pt Ar Hm D.T).q (gReal Pt h) (gReal Pt h) =
      gQ (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂)
        (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt h))
        (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt h)) := by
  rw [show capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt h) =
      gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (capRestrSmooth D Pt h) from
    graphRestr_apply (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂) h, gQ_ΦV, capQ_b]
  refine Eq.trans (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ _) ?_
  unfold capQb
  rw [capRestrSmooth_fst, capRestrSmooth_snd, wPair_dbar_cutCoeff _ D.disk₁ D.lt₁ D.wq₁,
    wPair_dbar_cutCoeff _ D.disk₂ D.lt₂ D.wq₂]
  exact (two_region_dbar_eq Pt Hm _ D.T.disj measurableSet_ball measurableSet_ball
    (ball_subset_target D.disk₁ D.lt₁) (ball_subset_target D.disk₂ D.lt₂)
    fun i z h1 h2 => (coeff_zero_of_vanishOff hv i z h1 h2).2).symm

theorem vanishOff_m (hv : VanishOff D Pt h) :
    ‖(twoChartClosedForm Pt Ar Hm D.T).ι (gReal Pt h)‖ ^ 2 =
      gM (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂)
        (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt h))
        (capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt h)) := by
  rw [show capCutRestr D Pt hcq hnq hcm hnm hr₁ hr₂ (gReal Pt h) =
      gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (capRestrSmooth D Pt h) from
    graphRestr_apply (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂) h, gM_ΦV, capM_b]
  refine Eq.trans (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ _) ?_
  unfold capMb
  rw [capRestrSmooth_fst, capRestrSmooth_snd, wPair_mass_cutCoeff _ D.lt₁ D.wm₁,
    wPair_mass_cutCoeff _ D.lt₂ D.wm₂]
  exact (two_region_scalar_eq Pt Ar Hm _ D.T.disj measurableSet_ball measurableSet_ball
    (ball_subset_target D.disk₁ D.lt₁) (ball_subset_target D.disk₂ D.lt₂)
    fun i z h1 h2 => (coeff_zero_of_vanishOff hv i z h1 h2).1).symm

theorem traceSmooth_eq_zero_of_vanishOff (hv : VanishOff D Pt h) (c : NeckCircle 𝔛)
    (hj : c.j = D.T.c₁.j ∨ c.j = D.T.c₂.j) (hr : c.j = D.T.c₁.j → r₁ ≤ c.r₀)
    (hr' : c.j = D.T.c₂.j → r₂ ≤ c.r₀) :
    traceSmooth c Pt Ar Hm h = 0 := by
  ext n
  rw [traceSmooth_apply]
  change traceCoord c (complexFibreLineEnergySectionEquiv _ _ _ _ h) n = 0
  unfold traceCoord
  have h0 : (fun θ => complexFibreOriginalLineCoefficient 𝔛
      (complexFibreLineEnergySectionEquiv _ _ _ _ h) c.j (cyl (Real.log c.r₀) θ)) =
      fun _ => 0 := by
    funext θ
    have hmem := c.cyl_mem θ
    have hn : ‖cyl (Real.log c.r₀) θ‖ = c.r₀ := by rw [norm_cyl, Real.exp_log c.r₀_pos]
    refine (coeff_zero_of_vanishOff hv c.j _ ?_ ?_).1
    · intro hp
      have hs := hp.1.2
      rcases hj with hj | hj
      · have := hp.2
        rw [regionPull] at hp
        have hT : ((complexFibreLineFrameChart 𝔛 c.j).symm.trans
            (complexFibreLineFrameChart 𝔛 D.T.c₁.j)) (cyl (Real.log c.r₀) θ) =
            cyl (Real.log c.r₀) θ := by
          rw [hj]; exact (complexFibreLineFrameChart 𝔛 D.T.c₁.j).right_inv (hj ▸ hmem)
        have hb : cyl (Real.log c.r₀) θ ∈ ball (0 : ℂ) r₁ := by rw [← hT]; exact hp.2
        rw [mem_ball, dist_zero_right, hn] at hb
        linarith [hr hj]
      · exact Set.disjoint_left.mp D.T.disj hs (hj ▸ (complexFibreLineFrameChart 𝔛 c.j).map_target hmem)
    · intro hp
      have hs := hp.1.2
      rcases hj with hj | hj
      · exact Set.disjoint_left.mp D.T.disj (hj ▸ (complexFibreLineFrameChart 𝔛 c.j).map_target hmem) hs
      · have hT : ((complexFibreLineFrameChart 𝔛 c.j).symm.trans
            (complexFibreLineFrameChart 𝔛 D.T.c₂.j)) (cyl (Real.log c.r₀) θ) =
            cyl (Real.log c.r₀) θ := by
          rw [hj]; exact (complexFibreLineFrameChart 𝔛 D.T.c₂.j).right_inv (hj ▸ hmem)
        have hb : cyl (Real.log c.r₀) θ ∈ ball (0 : ℂ) r₂ := by rw [← hT]; exact hp.2
        rw [mem_ball, dist_zero_right, hn] at hb
        linarith [hr' hj]
  rw [circleCoeff, h0, fourierCoeffOn_zero_fun, mul_zero]

theorem vanishOff_γ (hv : VanishOff D Pt h) :
    (twoChartClosedForm Pt Ar Hm D.T).γ (gReal Pt h) = 0 := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change neckTraceReal D.T.c₁ Pt Ar Hm (gReal Pt h) = 0
    rw [gReal_apply, neckTraceReal_ofSmooth,
      traceSmooth_eq_zero_of_vanishOff hv D.T.c₁ (Or.inl rfl) (fun _ => D.r₀₁.ge)
        (fun hj => absurd hj (fun e => ?_))]
    · rfl
    · have h1 := (complexFibreLineFrameChart 𝔛 D.T.c₁.j).map_target
        (D.disk₁ (mem_closedBall_self zero_le_one))
      exact Set.disjoint_left.mp D.T.disj h1 (e ▸ h1)
  · change neckTraceReal D.T.c₂ Pt Ar Hm (gReal Pt h) = 0
    rw [gReal_apply, neckTraceReal_ofSmooth,
      traceSmooth_eq_zero_of_vanishOff hv D.T.c₂ (Or.inr rfl)
        (fun hj => absurd hj (fun e => ?_)) (fun _ => D.r₀₂.ge)]
    · rfl
    · have h1 := (complexFibreLineFrameChart 𝔛 D.T.c₂.j).map_target
        (D.disk₂ (mem_closedBall_self zero_le_one))
      exact Set.disjoint_left.mp D.T.disj (e ▸ h1) h1

/-- **No outside part** for a section vanishing off the cap disks. -/
theorem restrOutRestr_eq_zero_of_vanishOff (hv : VanishOff D Pt h) :
    restrOutRestr (capRestrData D Pt hcq hnq hcm hnm hr₁ hr₂) (gReal Pt h) = 0 :=
  outRestr_eq_zero_of _ _ _ _ _ (vanishOff_q hcq hnq hcm hnm hr₁ hr₂ hv)
    (vanishOff_m hcq hnq hcm hnm hr₁ hr₂ hv) (vanishOff_γ hv)

end Generic

/-! ### The transfer of the reverse transfer -/

section Specific

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (g : complexFibreOpenSmoothLineZeroSubmodule (spinLineAtlas P) ⊤)

theorem rev_eq_ext (K₁ K₂ : TransferCutoff τ) (c : S.ι) {z : ℂ}
    (hz : z ∈ (differentialChart B τ S (Sum.inl c)).target) :
    complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂
          (revSection B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g)) c z = bc S P g c z := by
  obtain ⟨hzc, hx⟩ := (inl_target_iff B τ S c z).1 hz
  rw [coeff_transferSec B S P e₁ e₂ he₁ he₂ hcharts _ K₁ K₂ c hzc,
    transferFam_ext B S P e₁ e₂ he₁ he₂ hcharts _ K₁ K₂ c hx,
    coeff_revSection B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g (Sum.inl c) hz]
  rfl

theorem rev_eq_first (c : S.ι) {z : ℂ} (hT : z ∈ ((S.chart c).symm.trans (S.chart e₁)).source)
    (hm : revM₂ ρ₁ ρ₂ < ‖B.first ((S.chart c).symm z)‖)
    (h1 : ‖B.first ((S.chart c).symm z)‖ < 1) :
    complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) (secondCut τ h₁ h₁₂ h₂)
          (revSection B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g)) c z = bc S P g c z := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rev_radii h₁ h₁₂ h₂
  have hzc : z ∈ (S.chart c).target := hT.1
  have hf : (S.chart c).symm z ∈ B.first.source := by rw [← he₁]; exact hT.2
  set u := B.first ((S.chart c).symm z) with hu
  have hun : u ∈ (differentialChart B τ S (Sum.inr ())).target := by
    rw [inr_target]; exact ⟨by linarith, h1⟩
  rw [coeff_transferSec B S P e₁ e₂ he₁ he₂ hcharts _ _ _ c hzc,
    transferFam_first B S P e₁ e₂ he₁ he₂ hcharts _ _ _ c hzc hf h1, capCoeff₁,
    firstCut_one τ h₁ h₁₂ h₂ (by linarith), neckCoeff,
    coeff_revSection B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g (Sum.inr ()) hun,
    revFam_inr_first S P e₁ e₂ h₁ h₁₂ h₂ g (by linarith)]
  have := base_descent_val S P g c e₁ hzc hT.2
  rw [chart_e₁_eq B S e₁ he₁, ← hu] at this
  rw [this]
  simp

theorem rev_eq_second (c : S.ι) {z : ℂ} (hT : z ∈ ((S.chart c).symm.trans (S.chart e₂)).source)
    (hm : ‖τ.value‖ / revM₁ ρ₁ ρ₂ < ‖B.second ((S.chart c).symm z)‖)
    (h1 : ‖B.second ((S.chart c).symm z)‖ < 1) :
    complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) (secondCut τ h₁ h₁₂ h₂)
          (revSection B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g)) c z = bc S P g c z := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rev_radii h₁ h₁₂ h₂
  have hzc : z ∈ (S.chart c).target := hT.1
  have hf : (S.chart c).symm z ∈ B.second.source := by rw [← he₂]; exact hT.2
  set w := B.second ((S.chart c).symm z) with hwdef
  have hm1 : 0 < revM₁ ρ₁ ρ₂ := by linarith
  have hwpos : 0 < ‖w‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hm1.le) hm
  have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
  have hτw : ‖τ.value‖ < ‖w‖ := by
    have : ‖τ.value‖ < ‖τ.value‖ / revM₁ ρ₁ ρ₂ := by
      rw [lt_div_iff₀ hm1]; nlinarith
    linarith
  have hκ : ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) ≤ ‖w‖ := by
    have : ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) < ‖τ.value‖ / revM₁ ρ₁ ρ₂ :=
      div_lt_div_of_pos_left r6 hm1 r2
    linarith
  have hsmall : ‖τ.value / w‖ ≤ revM₁ ρ₁ ρ₂ := by
    rw [norm_div, div_le_iff₀ hwpos]
    rw [div_lt_iff₀ hm1] at hm
    linarith
  have hn : τ.value / w ∈ (differentialChart B τ S (Sum.inr ())).target := by
    rw [inr_target]; exact div_mem_neck hτw h1
  rw [coeff_transferSec B S P e₁ e₂ he₁ he₂ hcharts _ _ _ c hzc,
    transferFam_second B S P e₁ e₂ he₁ he₂ hcharts _ _ _ c hzc hf h1, capCoeff₂,
    secondCut_one τ h₁ h₁₂ h₂ hκ, neckCoeff,
    coeff_revSection B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g (Sum.inr ()) hn,
    revFam_inr_second S P e₁ e₂ h₁ h₁₂ h₂ g hsmall, div_div_cancel₀ τ.nonzero]
  have := base_descent_val S P g c e₂ hzc hT.2
  rw [chart_e₂_eq B S e₂ he₂, ← hwdef] at this
  rw [this]
  have hr := neckSpinRoot_ne_zero τ
  simp only [Complex.ofReal_one, one_mul, ← hwdef]
  field_simp
  rw [mul_div_assoc, mul_assoc, mul_div_cancel₀ _ τ.nonzero]

/-- **`E (revSection g) = g` outside the cap disks.** -/
theorem transfer_rev_ev (c : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (h1 : z ∉ regionPull (spinLineAtlas P) e₁ (ball 0 ρ₂) c)
    (h2 : z ∉ regionPull (spinLineAtlas P) e₂ (ball 0 (‖τ.value‖ / ρ₁)) c) :
    complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) (secondCut τ h₁ h₁₂ h₂)
          (revSection B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g)) c =ᶠ[𝓝 z] bc S P g c := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rev_radii h₁ h₁₂ h₂
  by_cases hx : (S.chart c).symm z ∈ (B.exterior : Set X)
  · have hzi : z ∈ (differentialChart B τ S (Sum.inl c)).target :=
      (inl_target_iff B τ S c z).2 ⟨hz, hx⟩
    filter_upwards [(differentialChart B τ S (Sum.inl c)).open_target.mem_nhds hzi] with w hw
    exact rev_eq_ext B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g _ _ c hw
  · rcases not_exterior_cases B hx with ⟨hf, hn⟩ | ⟨hf, hn⟩
    · set T := (S.chart c).symm.trans (S.chart e₁)
      have hzT : z ∈ T.source := ⟨hz, by rw [he₁]; exact hf⟩
      have hTv : ∀ w, T w = B.first ((S.chart c).symm w) := fun w => by
        simp only [T, OpenPartialHomeomorph.coe_trans, Function.comp_apply, he₁]
      have hge : ρ₂ ≤ ‖T z‖ := by
        by_contra hlt
        exact h1 ⟨hzT, by simpa [mem_ball, dist_zero_right] using lt_of_not_ge hlt⟩
      have hopen : IsOpen (T.source ∩ T ⁻¹' {v : ℂ | revM₂ ρ₁ ρ₂ < ‖v‖ ∧ ‖v‖ < 1}) :=
        T.continuousOn.isOpen_inter_preimage T.open_source
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const))
      have hmem : z ∈ T.source ∩ T ⁻¹' {v : ℂ | revM₂ ρ₁ ρ₂ < ‖v‖ ∧ ‖v‖ < 1} :=
        ⟨hzT, by linarith, by rw [hTv]; linarith⟩
      filter_upwards [hopen.mem_nhds hmem] with w hw
      rw [mem_inter_iff, mem_preimage, hTv] at hw
      exact rev_eq_first B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g c hw.1 hw.2.1 hw.2.2
    · set T := (S.chart c).symm.trans (S.chart e₂)
      have hzT : z ∈ T.source := ⟨hz, by rw [he₂]; exact hf⟩
      have hTv : ∀ w, T w = B.second ((S.chart c).symm w) := fun w => by
        simp only [T, OpenPartialHomeomorph.coe_trans, Function.comp_apply, he₂]
      have hge : ‖τ.value‖ / ρ₁ ≤ ‖T z‖ := by
        by_contra hlt
        exact h2 ⟨hzT, by simpa [mem_ball, dist_zero_right] using lt_of_not_ge hlt⟩
      have hlt : ‖τ.value‖ / revM₁ ρ₁ ρ₂ < ‖τ.value‖ / ρ₁ :=
        div_lt_div_of_pos_left r6 (by linarith) r1
      have hopen : IsOpen (T.source ∩ T ⁻¹' {v : ℂ | ‖τ.value‖ / revM₁ ρ₁ ρ₂ < ‖v‖ ∧ ‖v‖ < 1}) :=
        T.continuousOn.isOpen_inter_preimage T.open_source
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const))
      have hmem : z ∈ T.source ∩ T ⁻¹' {v : ℂ | ‖τ.value‖ / revM₁ ρ₁ ρ₂ < ‖v‖ ∧ ‖v‖ < 1} :=
        ⟨hzT, by linarith, by rw [hTv]; linarith⟩
      filter_upwards [hopen.mem_nhds hmem] with w hw
      rw [mem_inter_iff, mem_preimage, hTv] at hw
      exact rev_eq_second B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g c hw.1 hw.2.1 hw.2.2

end Specific

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
