module

public import RequestProject.Theta.Support.RiemannDegreeLocal
public import RequestProject.Theta.Support.RiemannStokes
public import RequestProject.Theta.Support.RiemannLocalize

/-!
# Riemann's theorem, layer R6: the global function `F_k = ψ G_k` and its regularity

Plan step R6 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). Fix `e` in the good set, the finite zero
set `Z`, and disjoint zero discs `D q` (`exists_zeroDiscs`). Put `ψ = 1 − Σ_{q ∈ Z} b̃_q` (the
transported bumps) and `F_k = ψ · G_k` with `G_k = corrLogDeriv … (Pi.single k 1)`.

* `bumpM_eventually_zero`: `b̃_{q′} = 0` near another zero `q`;
* `sum_bumpM_eventually_one`, **`psi_eventually_zero`**: `ψ = 0` near every zero;
* `chartSmooth_psi`;
* **`chartSmooth_re_F`, `chartSmooth_im_F`**: `F_k` is smooth in every chart, so the complex
  Stokes theorem `sum_integral_dbar_mul_holForm_eq_zero` applies to it.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter MeasureTheory
open scoped Topology Real ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean (localDbar)

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M} {e : κ → ℂ}

/-- Disjoint zero discs (the output of `exists_zeroDiscs`). -/
def ZeroDiscs.Disj (D : ∀ q : M, m.ZeroDisc p₀ e q) : Prop :=
  ∀ q₁ ∈ m.thetaZeros p₀ e, ∀ q₂ ∈ m.thetaZeros p₀ e, q₁ ≠ q₂ → Disjoint
    ((S.chart (atlasChartIdx S q₁)).symm ''
      Metric.ball (S.chart (atlasChartIdx S q₁) q₁) (2 * (D q₁).R))
    ((S.chart (atlasChartIdx S q₂)).symm ''
      Metric.ball (S.chart (atlasChartIdx S q₂) q₂) (2 * (D q₂).R))

variable (D : ∀ q : M, m.ZeroDisc p₀ e q) (Zf : Finset M)

theorem ZeroDisc.mem_image_center (q : M) :
    q ∈ (S.chart (atlasChartIdx S q)).symm ''
      Metric.ball (S.chart (atlasChartIdx S q) q) (2 * (D q).R) :=
  ⟨_, Metric.mem_ball_self (by linarith [(D q).R_pos]),
    (S.chart _).left_inv (mem_atlasChartIdx S q)⟩

theorem bumpM_eventually_zero (hD : ZeroDiscs.Disj D) {q q' : M} (hq : q ∈ m.thetaZeros p₀ e)
    (hq' : q' ∈ m.thetaZeros p₀ e) (hne : q ≠ q') : ∀ᶠ p in 𝓝 q, (D q').bumpM p = 0 := by
  have hK := (D q').isCompact_K
  have hnot : q ∉ (S.chart (atlasChartIdx S q')).symm ''
      Metric.closedBall (D q').c (D q').R := by
    intro hmem
    have h1 : q ∈ (S.chart (atlasChartIdx S q')).symm ''
        Metric.ball (S.chart (atlasChartIdx S q') q') (2 * (D q').R) :=
      image_mono (D q').closedBall_sub_ball hmem
    exact (hD q hq q' hq' hne).ne_of_mem (ZeroDisc.mem_image_center D q) h1 rfl
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with p hp
  exact (D q').bumpM_eq_zero hp

variable (hZf : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e)

/-- The cutoff `ψ = 1 − Σ_{q ∈ Z} b̃_q`. -/
def psi (p : M) : ℝ := 1 - ∑ q ∈ Zf, (D q).bumpM p

include hZf in
theorem bumpM_eventually_const (hD : ZeroDiscs.Disj D) {q : M} (hq : q ∈ m.thetaZeros p₀ e)
    (q' : M) (hq' : q' ∈ Zf) : ∃ c : ℝ, ∀ᶠ p in 𝓝 q, (D q').bumpM p = c := by
  by_cases h : q = q'
  · subst h; exact ⟨1, (D q).bumpM_eventually_one⟩
  · exact ⟨0, bumpM_eventually_zero D hD hq ((hZf q').1 hq') h⟩

include hZf in
/-- **`ψ = 0` near every zero.** -/
theorem psi_eventually_zero (hD : ZeroDiscs.Disj D) {q : M} (hq : q ∈ m.thetaZeros p₀ e) :
    ∀ᶠ p in 𝓝 q, psi D Zf p = 0 := by
  classical
  have hqZ : q ∈ Zf := (hZf q).2 hq
  have hothers : ∀ᶠ p in 𝓝 q, ∀ q' ∈ Zf.erase q, (D q').bumpM p = 0 :=
    (Zf.erase q).eventually_all.2 fun q' hq' =>
      bumpM_eventually_zero D hD hq ((hZf q').1 (Finset.mem_of_mem_erase hq'))
        (Finset.ne_of_mem_erase hq').symm
  filter_upwards [hothers, (D q).bumpM_eventually_one] with p hp h1
  rw [psi, ← Finset.add_sum_erase Zf _ hqZ, h1, Finset.sum_eq_zero hp]
  ring

theorem chartSmooth_psi : ChartSmooth S (psi D Zf) := fun i => by
  unfold psi
  exact contDiffOn_const.sub (ContDiffOn.sum fun q _ => (D q).chartSmooth_bumpM i)

/-- `F_k = ψ · G_k`. -/
def Fk (k : κ) (p : M) : ℂ := (psi D Zf p : ℂ) * m.corrLogDeriv p₀ e (Pi.single k 1) p

include hZf in
theorem contDiffOn_F_comp (hD : ZeroDiscs.Disj D) (k : κ) (j : S.ι) :
    ContDiffOn ℝ ∞ (fun z => Fk D Zf k ((S.chart j).symm z)) (S.chart j).target := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hZ : (S.chart j).symm z ∈ m.thetaZeros p₀ e
  · have h0 := psi_eventually_zero D Zf hZf hD hZ
    have h1 := ((S.chart j).continuousAt_symm hz).eventually h0
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [h1] with w hw
    simp [Fk, hw]
  · have hψ : ContDiffAt ℝ ∞ (fun w => ((psi D Zf ((S.chart j).symm w) : ℝ) : ℂ)) z :=
      ofRealCLM.contDiff.contDiffAt.comp z
        ((chartSmooth_psi D Zf j).contDiffAt ((S.chart j).open_target.mem_nhds hz))
    exact hψ.mul (contDiffAt_G_comp e _ j hz hZ)

include hZf in
theorem chartSmooth_re_F (hD : ZeroDiscs.Disj D) (k : κ) :
    ChartSmooth S fun p => (Fk D Zf k p).re := fun j =>
  reCLM.contDiff.comp_contDiffOn (contDiffOn_F_comp D Zf hZf hD k j)

include hZf in
theorem chartSmooth_im_F (hD : ZeroDiscs.Disj D) (k : κ) :
    ChartSmooth S fun p => (Fk D Zf k p).im := fun j =>
  imCLM.contDiff.comp_contDiffOn (contDiffOn_F_comp D Zf hZf hD k j)

end NondegChainMarking

end ArithCoh.Theta

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean (localDbar)

universe u' w'

variable {M : Type u'} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w'} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M} {e : κ → ℂ}
variable (D : ∀ q : M, m.ZeroDisc p₀ e q) (Zf : Finset M)
variable (hZf : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e)

/-- The cutoff density at the zero `q`: `b̃_q · ∂̄G_k ∧ ω_k + ∂̄b̃_q · G_k ω_k` in the chart `i`. -/
def cutDensity (q : M) (k : κ) (i : S.ι) (z : ℂ) : ℂ :=
  ((D q).bumpM ((S.chart i).symm z) : ℂ) * m.corrDensity k i z +
    localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z *
      m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart i).symm z) * (m.normalizedBasis k).1 i z

theorem differentiableAt_bumpM_comp (q : M) {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target) :
    DifferentiableAt ℝ (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z :=
  ofRealCLM.differentiableAt.comp z ((D q).chartSmooth_bumpM.differentiableAt hz)

include hZf in
/-- **The pointwise identity** `∂̄F_k · ω_k = ∂̄G_k ∧ ω_k − Σ_q cutDensity_q`. -/
theorem localDbar_F_mul (hD : ZeroDiscs.Disj D) (k : κ) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) :
    localDbar (fun w => Fk D Zf k ((S.chart i).symm w)) z * (m.normalizedBasis k).1 i z =
      m.corrDensity k i z - ∑ q ∈ Zf, cutDensity D q k i z := by
  set p := (S.chart i).symm z
  have hsum_cut : ∑ q ∈ Zf, cutDensity D q k i z =
      ((∑ q ∈ Zf, (D q).bumpM p : ℝ) : ℂ) * m.corrDensity k i z +
        (∑ q ∈ Zf, localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z) *
          m.corrLogDeriv p₀ e (Pi.single k 1) p * (m.normalizedBasis k).1 i z := by
    simp only [cutDensity, Finset.sum_add_distrib, ofReal_sum, Finset.sum_mul]
    rfl
  rw [hsum_cut]
  by_cases hZ : p ∈ m.thetaZeros p₀ e
  · -- at a zero: everything is locally constant
    have hψ := psi_eventually_zero D Zf hZf hD hZ
    have hψ' := ((S.chart i).continuousAt_symm hz).eventually hψ
    have hF0 : (fun w => Fk D Zf k ((S.chart i).symm w)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hψ'] with w hw
      simp [Fk, hw]
    have hb0 : ∀ q ∈ Zf, localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z = 0 := by
      intro q hq
      obtain ⟨c, hc⟩ := bumpM_eventually_const D Zf hZf hD hZ q hq
      refine localDbar_eq_zero_of_eventuallyEq_const (c := (c : ℂ)) ?_
      filter_upwards [((S.chart i).continuousAt_symm hz).eventually hc] with w hw
      simp [hw]
    have h1 : ∑ q ∈ Zf, (D q).bumpM p = 1 := by
      have := hψ.self_of_nhds
      rw [psi] at this
      linarith
    rw [localDbar_eq_zero_of_eventuallyEq_const hF0, Finset.sum_eq_zero hb0, h1]
    simp
  · have hψd : DifferentiableAt ℝ (fun w => ((psi D Zf ((S.chart i).symm w) : ℝ) : ℂ)) z :=
      ofRealCLM.differentiableAt.comp z ((chartSmooth_psi D Zf).differentiableAt hz)
    have hGd : DifferentiableAt ℝ
        (fun w => m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart i).symm w)) z :=
      (contDiffAt_G_comp e _ i hz hZ).differentiableAt (by simp)
    have hF : (fun w => Fk D Zf k ((S.chart i).symm w)) = fun w =>
        ((psi D Zf ((S.chart i).symm w) : ℝ) : ℂ) *
          m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart i).symm w) := rfl
    have hψ : (fun w => ((psi D Zf ((S.chart i).symm w) : ℝ) : ℂ)) = fun w =>
        1 - ∑ q ∈ Zf, ((D q).bumpM ((S.chart i).symm w) : ℂ) := by
      funext w; simp [psi]
    rw [hF, localDbar_mul hψd hGd, hψ, localDbar_const_sub,
      localDbar_finset_sum _ fun q _ => differentiableAt_bumpM_comp D q hz,
      localDbar_G_comp e k i hz hZ]
    have hl : ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
        ((starRingEnd ℂ) ((m.normalizedBasis l).1 i z) * (m.normalizedBasis k).1 i z) =
        (∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
          (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)) * (m.normalizedBasis k).1 i z := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [corrDensity, hl, ofReal_sum]
    set A := ∑ q ∈ Zf, localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z
    set B := ∑ q ∈ Zf, ((D q).bumpM p : ℂ)
    set T := ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
      (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)
    have hpsi : ((psi D Zf ((S.chart i).symm z) : ℝ) : ℂ) = 1 - B := by simp [psi, B, p]
    rw [hpsi]
    linear_combination ((1 - B) * T * (m.normalizedBasis k).1 i z * π) * I_sq

theorem contDiffOn_bumpM_comp (q : M) (i : S.ι) :
    ContDiffOn ℝ ∞ (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) (S.chart i).target :=
  ofRealCLM.contDiff.comp_contDiffOn ((D q).chartSmooth_bumpM i)

theorem continuousOn_localDbar_bumpM_comp (q : M) (i : S.ι) :
    ContinuousOn (localDbar fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ))
      (S.chart i).target :=
  ArithCoh.Archimedean.dbarCoefficient.continuous.comp_continuousOn
    ((contDiffOn_bumpM_comp D q i).continuousOn_fderiv_of_isOpen (S.chart i).open_target
      (by simp))

/-- `cutDensity` vanishes off `K_q = φ_q⁻¹ B̄(c_q, R_q)`. -/
theorem cutDensity_eq_zero (q : M) (k : κ) {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    (hK : (S.chart i).symm z ∉
      (S.chart (atlasChartIdx S q)).symm '' Metric.closedBall (D q).c (D q).R) :
    cutDensity D q k i z = 0 := by
  have hev : ∀ᶠ w in 𝓝 z, (S.chart i).symm w ∉
      (S.chart (atlasChartIdx S q)).symm '' Metric.closedBall (D q).c (D q).R :=
    ((S.chart i).continuousAt_symm hz).preimage_mem_nhds
      ((D q).isCompact_K.isClosed.isOpen_compl.mem_nhds hK)
  have h0 : localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z = 0 := by
    refine localDbar_eq_zero_of_eventuallyEq_const (c := 0) ?_
    filter_upwards [hev] with w hw
    simp [(D q).bumpM_eq_zero hw]
  simp [cutDensity, h0, (D q).bumpM_eq_zero hK]

include hZf in
theorem continuousOn_cutDensity (hD : ZeroDiscs.Disj D) {q : M} (hq : q ∈ Zf) (k : κ)
    (i : S.ι) : ContinuousOn (cutDensity D q k i) (S.chart i).target := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hnhds := (S.chart i).open_target.mem_nhds hz
  have h1 : ContinuousAt (fun z => ((D q).bumpM ((S.chart i).symm z) : ℂ) *
      m.corrDensity k i z) z :=
    ((contDiffOn_bumpM_comp D q i).continuousOn.continuousAt hnhds).mul
      ((m.corrDensity_continuousOn k i).continuousAt hnhds)
  by_cases hZ : (S.chart i).symm z ∈ m.thetaZeros p₀ e
  · obtain ⟨c, hc⟩ := bumpM_eventually_const D Zf hZf hD hZ q hq
    have hc' := ((S.chart i).continuousAt_symm hz).eventually hc
    refine h1.congr ?_
    filter_upwards [hc'.eventually_nhds] with w hw
    have : localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) w = 0 := by
      refine localDbar_eq_zero_of_eventuallyEq_const (c := (c : ℂ)) ?_
      filter_upwards [hw] with x hx
      simp [hx]
    simp [cutDensity, this]
  · have hG : ContinuousAt (fun w => m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart i).symm w)) z :=
      (contDiffAt_G_comp e _ i hz hZ).continuousAt
    exact h1.add ((((continuousOn_localDbar_bumpM_comp D q i).continuousAt hnhds).mul hG).mul
      ((holForm_continuousOn _ i).continuousAt hnhds))

/-- **The cocycle of `cutDensity`** (a genuine 2-form). -/
theorem cutDensity_cocycle (q : M) (k : κ) {i j : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    cutDensity D q k i z = (normSq (deriv (transition S.chart i j) z) : ℂ) *
      cutDensity D q k j (transition S.chart i j z) := by
  set τ := transition S.chart i j
  have hτz : τ z ∈ (S.chart j).target := (τ.map_source hz).1
  have hp : (S.chart j).symm (τ z) = (S.chart i).symm z := (S.chart j).left_inv hz.2
  have hτ := ArithCoh.Jorgenson.Degeneration.Conformal.transition_hasDerivAt S.chart S.holo i j hz
  have hev : (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) =ᶠ[𝓝 z]
      (fun w => ((D q).bumpM ((S.chart j).symm w) : ℂ)) ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    simp only [Function.comp_apply]
    rw [show (S.chart j).symm (τ w) = (S.chart i).symm w from (S.chart j).left_inv hw.2]
  have hdb : localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z =
      localDbar (fun w => ((D q).bumpM ((S.chart j).symm w) : ℂ)) (τ z) *
        (starRingEnd ℂ) (deriv τ z) := by
    rw [localDbar_congr hev]
    exact localDbar_comp_holo (differentiableAt_bumpM_comp D q hτz) hτ
  unfold cutDensity
  rw [hdb, m.corrDensity_cocycle k hz, hp, holForm_cocycle (m.normalizedBasis k) hz,
    Complex.normSq_eq_conj_mul_self]
  ring

include hZf in
/-- **Localisation of the cutoff terms to the chart of `q`.** -/
theorem sum_integral_cutDensity (P : ChartPartition S) (hD : ZeroDiscs.Disj D) {q : M}
    (hq : q ∈ Zf) (k : κ) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) * cutDensity D q k i z =
      ∫ z in (S.chart (atlasChartIdx S q)).target, cutDensity D q k (atlasChartIdx S q) z :=
  sum_partition_integral_eq_chart P (fun i => cutDensity D q k i)
    (fun _ _ _ hz => cutDensity_cocycle D q k hz)
    (fun i => continuousOn_cutDensity D Zf hZf hD hq k i) (atlasChartIdx S q)
    (D q).isCompact_K (symm_image_subset_source (D q).closedBall_sub_target)
    (fun _ _ hz hK => cutDensity_eq_zero D q k hz hK)

end NondegChainMarking

end ArithCoh.Theta
