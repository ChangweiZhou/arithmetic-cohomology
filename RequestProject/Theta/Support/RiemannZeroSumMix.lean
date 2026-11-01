module

public import RequestProject.Theta.Support.RiemannDegreeChart

/-!
# Riemann's theorem, layer R7 (the mixed Stokes computation)

Plan step R7 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). The R6 computation with the weight `ω_j` in
place of `ω_k`: for `e` in the good set and disjoint zero discs `D` (centred at the zeros of
`θ(AJ(·) − e)`),

  `Σ_q ∫ ∂̄χ_q · ω_j · ∂_k log θ(L_q − e) = −π δ_{jk}`   (**`sum_integral_localDbar_logDeriv_mix`**).

* `corrDensityMix k j` (the chart density of `∂̄G_k ∧ ω_j`), `sum_corrDensityMix_eq`
  (`= −π δ_{jk}`, from `formInner_normalizedBasis` and `Y⁻¹ Y = 1`);
* `cutDensityMix`, `localDbar_F_mul_mix` (pointwise `∂̄F_k ω_j = ∂̄G_k∧ω_j − Σ_q cut_q`),
  continuity, cocycle, localisation `sum_integral_cutDensityMix`;
* `integral_cutDensityMix_chart`: in the chart of `q`, `∫ cut_q = ∫ ∂̄χ_q ω_j ∂_k log θ(L_q − e)`
  (integration by parts against `2πi ⟨Y⁻¹ Im(L − e), e_k⟩ ω_j`).
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter MeasureTheory TopologicalSpace
open scoped Topology Real ContDiff Distributions

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean (localDbar)

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable (m : NondegChainMarking S κ)

/-- The chart density of `∂̄G_k ∧ ω_j`: `−π Σ_l (Y⁻¹)_{kl} conj(ω_l) ω_j`. -/
def corrDensityMix (k j : κ) (i : S.ι) (z : ℂ) : ℂ :=
  -(π : ℂ) * ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
    ((starRingEnd ℂ) ((m.normalizedBasis l).1 i z) * (m.normalizedBasis j).1 i z)

theorem corrDensityMix_cocycle (k j : κ) {i i' : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i i').source) :
    m.corrDensityMix k j i z = (normSq (deriv (transition S.chart i i') z) : ℂ) *
      m.corrDensityMix k j i' (transition S.chart i i' z) := by
  unfold corrDensityMix
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [holForm_cocycle (m.normalizedBasis l) hz, holForm_cocycle (m.normalizedBasis j) hz, map_mul,
    Complex.normSq_eq_conj_mul_self]
  ring

theorem corrDensityMix_continuousOn (k j : κ) (i : S.ι) :
    ContinuousOn (m.corrDensityMix k j i) (S.chart i).target := by
  unfold corrDensityMix
  refine continuousOn_const.mul (continuousOn_finset_sum _ fun l _ => continuousOn_const.mul
    ((continuous_conj.comp_continuousOn (holForm_continuousOn _ i)).mul
      (holForm_continuousOn _ i)))

/-- **`∫_M ∂̄G_k ∧ ω_j = −π δ_{jk}`.** -/
theorem sum_corrDensityMix_eq (P : ChartPartition S) (k j : κ) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) * m.corrDensityMix k j i z =
      -(π : ℂ) * (if j = k then 1 else 0) := by
  letI := S.fintype
  set Y := imMat m.periodMatrix
  have hint : ∀ i l, IntegrableOn (fun z => ((P.toPartitionOfUnity i ((S.chart i).symm z) :
      ℝ) : ℂ) * (m.normalizedBasis j).1 i z * (starRingEnd ℂ) ((m.normalizedBasis l).1 i z))
      (S.chart i).target := by
    intro i l
    have hρc : ContinuousOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z))
        (S.chart i).target :=
      (P.toPartitionOfUnity i).continuous.comp_continuousOn (S.chart i).continuousOn_symm
    refine integrableOn_target_of_vanishC i
      (((continuous_ofReal.comp_continuousOn hρc).mul (holForm_continuousOn _ i)).mul
        (continuous_conj.comp_continuousOn (holForm_continuousOn _ i)))
      (isClosed_tsupport _).isCompact (P.subordinate i) fun z _ hz => ?_
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hpt : ∀ i z, ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
      m.corrDensityMix k j i z = ∑ l, (-(π : ℂ) * ((Y⁻¹ k l : ℝ) : ℂ)) *
        (((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
          (m.normalizedBasis j).1 i z * (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)) := by
    intro i z
    simp only [corrDensityMix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [hpt]
  rw [Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun l _ => (hint i l).const_mul _]
  rw [Finset.sum_comm]
  simp only [integral_const_mul, ← Finset.mul_sum]
  have hfi : ∀ l, ∑ i, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
        (m.normalizedBasis j).1 i z * (starRingEnd ℂ) ((m.normalizedBasis l).1 i z) =
      ((m.periodMatrix j l).im : ℂ) := by
    intro l
    rw [← m.formInner_normalizedBasis P j l, formInner, finsum_eq_sum_of_fintype]
  simp only [hfi]
  have hsymm : Yᵀ = Y := imMat_transpose m.isSiegel.1
  have hinv : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_imMat m.isSiegel.2)
  have hkj : ∑ l, Y⁻¹ k l * Y j l = (1 : Matrix κ κ ℝ) k j := by
    rw [← hinv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hsymm, Matrix.transpose_apply, hsymm]
  have : ∑ l, -(π : ℂ) * ((Y⁻¹ k l : ℝ) : ℂ) * ((m.periodMatrix j l).im : ℂ) =
      -(π : ℂ) * (((∑ l, Y⁻¹ k l * Y j l : ℝ)) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Y, imMat, Matrix.map_apply]
    ring
  rw [this, hkj, Matrix.one_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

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

/-- The mixed cutoff density at the zero `q`: `b̃_q · ∂̄G_k ∧ ω_j + ∂̄b̃_q · G_k ω_j`. -/
def cutDensityMix (q : M) (k j : κ) (i : S.ι) (z : ℂ) : ℂ :=
  ((D q).bumpM ((S.chart i).symm z) : ℂ) * m.corrDensityMix k j i z +
    localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z *
      m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart i).symm z) * (m.normalizedBasis j).1 i z

include hZf in
/-- **The pointwise identity** `∂̄F_k · ω_j = ∂̄G_k ∧ ω_j − Σ_q cutDensityMix_q`. -/
theorem localDbar_F_mul_mix (hD : ZeroDiscs.Disj D) (k j : κ) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) :
    localDbar (fun w => Fk D Zf k ((S.chart i).symm w)) z * (m.normalizedBasis j).1 i z =
      m.corrDensityMix k j i z - ∑ q ∈ Zf, cutDensityMix D q k j i z := by
  set p := (S.chart i).symm z
  have hsum_cut : ∑ q ∈ Zf, cutDensityMix D q k j i z =
      ((∑ q ∈ Zf, (D q).bumpM p : ℝ) : ℂ) * m.corrDensityMix k j i z +
        (∑ q ∈ Zf, localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z) *
          m.corrLogDeriv p₀ e (Pi.single k 1) p * (m.normalizedBasis j).1 i z := by
    simp only [cutDensityMix, Finset.sum_add_distrib, ofReal_sum, Finset.sum_mul]
    rfl
  rw [hsum_cut]
  by_cases hZ : p ∈ m.thetaZeros p₀ e
  · have hψ := psi_eventually_zero D Zf hZf hD hZ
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
        ((starRingEnd ℂ) ((m.normalizedBasis l).1 i z) * (m.normalizedBasis j).1 i z) =
        (∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
          (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)) * (m.normalizedBasis j).1 i z := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [corrDensityMix, hl, ofReal_sum]
    set A := ∑ q ∈ Zf, localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z
    set B := ∑ q ∈ Zf, ((D q).bumpM p : ℂ)
    set T := ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
      (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)
    have hpsi : ((psi D Zf ((S.chart i).symm z) : ℝ) : ℂ) = 1 - B := by simp [psi, B, p]
    rw [hpsi]
    linear_combination ((1 - B) * T * (m.normalizedBasis j).1 i z * π) * I_sq

/-- `cutDensityMix` vanishes off `K_q = φ_q⁻¹ B̄(c_q, R_q)`. -/
theorem cutDensityMix_eq_zero (q : M) (k j : κ) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target)
    (hK : (S.chart i).symm z ∉
      (S.chart (atlasChartIdx S q)).symm '' Metric.closedBall (D q).c (D q).R) :
    cutDensityMix D q k j i z = 0 := by
  have hev : ∀ᶠ w in 𝓝 z, (S.chart i).symm w ∉
      (S.chart (atlasChartIdx S q)).symm '' Metric.closedBall (D q).c (D q).R :=
    ((S.chart i).continuousAt_symm hz).preimage_mem_nhds
      ((D q).isCompact_K.isClosed.isOpen_compl.mem_nhds hK)
  have h0 : localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z = 0 := by
    refine localDbar_eq_zero_of_eventuallyEq_const (c := 0) ?_
    filter_upwards [hev] with w hw
    simp [(D q).bumpM_eq_zero hw]
  simp [cutDensityMix, h0, (D q).bumpM_eq_zero hK]

include hZf in
theorem continuousOn_cutDensityMix (hD : ZeroDiscs.Disj D) {q : M} (hq : q ∈ Zf) (k j : κ)
    (i : S.ι) : ContinuousOn (cutDensityMix D q k j i) (S.chart i).target := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hnhds := (S.chart i).open_target.mem_nhds hz
  have h1 : ContinuousAt (fun z => ((D q).bumpM ((S.chart i).symm z) : ℂ) *
      m.corrDensityMix k j i z) z :=
    ((contDiffOn_bumpM_comp D q i).continuousOn.continuousAt hnhds).mul
      ((m.corrDensityMix_continuousOn k j i).continuousAt hnhds)
  by_cases hZ : (S.chart i).symm z ∈ m.thetaZeros p₀ e
  · obtain ⟨c, hc⟩ := bumpM_eventually_const D Zf hZf hD hZ q hq
    have hc' := ((S.chart i).continuousAt_symm hz).eventually hc
    refine h1.congr ?_
    filter_upwards [hc'.eventually_nhds] with w hw
    have : localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) w = 0 := by
      refine localDbar_eq_zero_of_eventuallyEq_const (c := (c : ℂ)) ?_
      filter_upwards [hw] with x hx
      simp [hx]
    simp [cutDensityMix, this]
  · have hG : ContinuousAt (fun w => m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart i).symm w)) z :=
      (contDiffAt_G_comp e _ i hz hZ).continuousAt
    exact h1.add ((((continuousOn_localDbar_bumpM_comp D q i).continuousAt hnhds).mul hG).mul
      ((holForm_continuousOn _ i).continuousAt hnhds))

theorem cutDensityMix_cocycle (q : M) (k j : κ) {i i' : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i i').source) :
    cutDensityMix D q k j i z = (normSq (deriv (transition S.chart i i') z) : ℂ) *
      cutDensityMix D q k j i' (transition S.chart i i' z) := by
  set τ := transition S.chart i i'
  have hτz : τ z ∈ (S.chart i').target := (τ.map_source hz).1
  have hp : (S.chart i').symm (τ z) = (S.chart i).symm z := (S.chart i').left_inv hz.2
  have hτ := ArithCoh.Jorgenson.Degeneration.Conformal.transition_hasDerivAt S.chart S.holo i i' hz
  have hev : (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) =ᶠ[𝓝 z]
      (fun w => ((D q).bumpM ((S.chart i').symm w) : ℂ)) ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    simp only [Function.comp_apply]
    rw [show (S.chart i').symm (τ w) = (S.chart i).symm w from (S.chart i').left_inv hw.2]
  have hdb : localDbar (fun w => ((D q).bumpM ((S.chart i).symm w) : ℂ)) z =
      localDbar (fun w => ((D q).bumpM ((S.chart i').symm w) : ℂ)) (τ z) *
        (starRingEnd ℂ) (deriv τ z) := by
    rw [localDbar_congr hev]
    exact localDbar_comp_holo (differentiableAt_bumpM_comp D q hτz) hτ
  unfold cutDensityMix
  rw [hdb, m.corrDensityMix_cocycle k j hz, hp, holForm_cocycle (m.normalizedBasis j) hz,
    Complex.normSq_eq_conj_mul_self]
  ring

include hZf in
/-- **Localisation of the mixed cutoff terms to the chart of `q`.** -/
theorem sum_integral_cutDensityMix (P : ChartPartition S) (hD : ZeroDiscs.Disj D) {q : M}
    (hq : q ∈ Zf) (k j : κ) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) * cutDensityMix D q k j i z =
      ∫ z in (S.chart (atlasChartIdx S q)).target, cutDensityMix D q k j (atlasChartIdx S q) z :=
  sum_partition_integral_eq_chart P (fun i => cutDensityMix D q k j i)
    (fun _ _ _ hz => cutDensityMix_cocycle D q k j hz)
    (fun i => continuousOn_cutDensityMix D Zf hZf hD hq k j i) (atlasChartIdx S q)
    (D q).isCompact_K (symm_image_subset_source (D q).closedBall_sub_target)
    (fun _ _ hz hK => cutDensityMix_eq_zero D q k j hz hK)

namespace ZeroDisc

variable {q : M} (Dq : m.ZeroDisc p₀ e q)

/-- The smooth term `s_{kj} = ⟨Y⁻¹ Im(L − e), e_k⟩ ω_j`. -/
def sMix (k j : κ) (w : ℂ) : ℂ :=
  thetaImCorr m.periodMatrix (Dq.L w - e) (Pi.single k 1) *
    (m.normalizedBasis j).1 (atlasChartIdx S q) w

theorem contDiffOn_sMix (k j : κ) :
    ContDiffOn ℝ ∞ (fun w => 2 * π * I * Dq.sMix k j w) (Metric.ball Dq.c (2 * Dq.R)) := by
  refine contDiffOn_const.mul ?_
  have hL : ContDiffOn ℝ ∞ (fun w => Dq.L w - e) (Metric.ball Dq.c (2 * Dq.R)) :=
    ((Dq.lift.differentiableOn.sub_const e).contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
  exact ((contDiff_thetaImCorr _ _).comp_contDiffOn hL).mul
    (((Dq.holo_on_ball j).contDiffOn Metric.isOpen_ball).restrict_scalars ℝ)

/-- **`2πi ∂̄s_{kj} = ∂̄G_k ∧ ω_j`** on the disc. -/
theorem localDbar_sMix (k j : κ) {z : ℂ} (hz : z ∈ Metric.ball Dq.c (2 * Dq.R)) :
    localDbar (fun w => 2 * π * I * Dq.sMix k j w) z =
      m.corrDensityMix k j (atlasChartIdx S q) z := by
  set i := atlasChartIdx S q
  have hnh : Metric.ball Dq.c (2 * Dq.R) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  have hLd : DifferentiableAt ℂ (fun w => Dq.L w - e) z :=
    (Dq.lift.differentiableOn.differentiableAt hnh).sub_const e
  have hy : DifferentiableAt ℝ
      (fun w => thetaImCorr m.periodMatrix (Dq.L w - e) (Pi.single k 1)) z :=
    ((contDiff_thetaImCorr _ _).differentiable (by simp) _).comp z (hLd.restrictScalars ℝ)
  have hωd : DifferentiableAt ℂ ((m.normalizedBasis j).1 i) z :=
    (Dq.holo_on_ball j).differentiableAt hnh
  rw [show (fun w => 2 * π * I * Dq.sMix k j w) = fun w => 2 * π * I *
      (thetaImCorr m.periodMatrix (Dq.L w - e) (Pi.single k 1) * (m.normalizedBasis j).1 i w)
    from rfl,
    localDbar_const_mul (f := fun w => thetaImCorr m.periodMatrix (Dq.L w - e) (Pi.single k 1) *
      (m.normalizedBasis j).1 i w) _ (hy.mul (hωd.restrictScalars ℝ)),
    localDbar_mul (f := fun w => thetaImCorr m.periodMatrix (Dq.L w - e) (Pi.single k 1))
      (g := (m.normalizedBasis j).1 i) hy (hωd.restrictScalars ℝ),
    localDbar_eq_zero_of_holo hωd, localDbar_thetaImCorr m.periodMatrix (Dq.deriv z hz) e]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, add_zero, corrDensityMix]
  have hcol : ∀ f : κ → κ → ℂ, (∑ x, ∑ l, if x = k then f x l else 0) = ∑ l, f k l := by
    intro f
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [hcol]
  have hl : ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
      ((starRingEnd ℂ) ((m.normalizedBasis l).1 i z) * (m.normalizedBasis j).1 i z) =
      (∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
        (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)) * (m.normalizedBasis j).1 i z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hl]
  set T := ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
      (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)
  linear_combination (T * (m.normalizedBasis j).1 i z * π) * I_sq

theorem continuousAt_GMix {z : ℂ} (hz : z ∈ Metric.ball Dq.c (2 * Dq.R)) (hzc : z ≠ Dq.c)
    (k j : κ) :
    ContinuousAt (fun z => m.corrLogDeriv p₀ e (Pi.single k 1)
      ((S.chart (atlasChartIdx S q)).symm z) * (m.normalizedBasis j).1 (atlasChartIdx S q) z) z :=
  (contDiffAt_G_comp e _ _ (Dq.ball_sub hz) (Dq.symm_not_mem_thetaZeros hz hzc)).continuousAt.mul
    ((Dq.holo_on_ball j).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz))

/-- The holomorphic part `ω_j ∂_k log θ(L − e)` on the punctured disc. -/
def logDerivMix (k j : κ) (z : ℂ) : ℂ :=
  (m.normalizedBasis j).1 (atlasChartIdx S q) z *
    thetaLogDeriv m.periodMatrix (Dq.L z - e) (Pi.single k 1)

theorem continuousAt_logDerivMix {z : ℂ} (hz : z ∈ Metric.ball Dq.c (2 * Dq.R)) (hzc : z ≠ Dq.c)
    (k j : κ) : ContinuousAt (Dq.logDerivMix k j) z := by
  have hnh : Metric.ball Dq.c (2 * Dq.R) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  have hLd : DifferentiableAt ℂ (fun w => Dq.L w - e) z :=
    (Dq.lift.differentiableOn.differentiableAt hnh).sub_const e
  unfold logDerivMix thetaLogDeriv
  exact ((Dq.holo_on_ball j).continuousOn.continuousAt hnh).mul
    ((((differentiable_fderiv_riemannTheta_apply m.isSiegel.2 _) _).comp z hLd).continuousAt.div
      (((riemannTheta_differentiable m.isSiegel.2) _).comp z hLd).continuousAt
      (Dq.isolated z hz hzc))

end ZeroDisc

/-- **The mixed chart computation at one zero**:
`∫_{chart q} cutDensityMix_q = ∫ ∂̄χ_q · ω_j ∂_k log θ(L_q − e)`. -/
theorem integral_cutDensityMix_chart (q : M) (k j : κ) :
    ∫ z in (S.chart (atlasChartIdx S q)).target, cutDensityMix D q k j (atlasChartIdx S q) z =
      ∫ z, localDbar (D q).test z * (D q).logDerivMix k j z := by
  set Dq := D q
  set i := atlasChartIdx S q
  set χ := Dq.test
  have hΩt : (Dq.Ω₀ : Set ℂ) ⊆ (S.chart i).target := Dq.ball_sub
  set g : ℂ → ℂ := fun z => χ z * m.corrDensityMix k j i z +
    localDbar χ z * (m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart i).symm z) *
      (m.normalizedBasis j).1 i z)
  have hout : ∀ z, z ∉ Metric.closedBall Dq.c Dq.R → χ z = 0 ∧ localDbar χ z = 0 := fun z hz =>
    ⟨by show Dq.test z = 0; rw [ZeroDisc.test_apply, Dq.bump_eq_zero hz, ofReal_zero],
      Dq.localDbar_test_eq_zero_of_not_mem hz⟩
  have h1 : ∫ z in (S.chart i).target, cutDensityMix D q k j i z = ∫ z, g z := by
    have hb : ∀ w ∈ (S.chart i).target, ((Dq.bumpM ((S.chart i).symm w) : ℝ) : ℂ) = χ w :=
      fun w hw => by rw [ZeroDisc.bumpM, chartPull_symm hw]; rfl
    calc ∫ z in (S.chart i).target, cutDensityMix D q k j i z
        = ∫ z in (S.chart i).target, g z := by
          refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z hz => ?_
          have hev : (fun w => ((Dq.bumpM ((S.chart i).symm w) : ℝ) : ℂ)) =ᶠ[𝓝 z] χ := by
            filter_upwards [(S.chart i).open_target.mem_nhds hz] with w hw
            exact hb w hw
          simp only [cutDensityMix, g]
          rw [hb z hz, localDbar_congr hev, mul_assoc]
      _ = ∫ z, g z := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
          obtain ⟨a, b⟩ := hout z fun h => hz (Dq.closedBall_sub_target h)
          simp only [g, a, b, zero_mul, add_zero]
  rw [h1]
  -- pointwise: `G_k ω_j = ω_j ∂_k log θ + 2πi s_{kj}` where `∂̄χ ≠ 0`
  have hpt : g = fun z => (χ z * m.corrDensityMix k j i z +
      localDbar χ z * Dq.logDerivMix k j z) + localDbar χ z * (2 * π * I * Dq.sMix k j z) := by
    funext z
    simp only [g]
    by_cases h0 : localDbar χ z = 0
    · simp [h0]
    obtain ⟨hz, hzc⟩ := Dq.mem_of_localDbar_test_ne h0
    have hθ := Dq.isolated z hz hzc
    rw [Dq.lift.corrLogDeriv_eq e _ hz hθ, ZeroDisc.logDerivMix, ZeroDisc.sMix, thetaLogDerivCorr]
    ring
  simp only [hpt]
  have hcorrC : ContinuousOn (m.corrDensityMix k j i) Dq.Ω₀ :=
    (m.corrDensityMix_continuousOn k j i).mono hΩt
  have hAs : Integrable fun z => χ z * m.corrDensityMix k j i z :=
    integrable_mul_of_tsupport_subset χ.contDiff.continuous χ.hasCompactSupport χ.tsupport_subset
      hcorrC
  have hBs : Integrable fun z => localDbar χ z * Dq.logDerivMix k j z :=
    integrable_localDbar_mul_off χ Dq.test_eventually_one fun z hz hzc =>
      Dq.continuousAt_logDerivMix hz hzc k j
  have hCs : Integrable fun z => localDbar χ z * (2 * π * I * Dq.sMix k j z) :=
    integrable_localDbar_mul χ (Dq.contDiffOn_sMix k j).continuousOn
  have hAB : Integrable fun z => χ z * m.corrDensityMix k j i z +
      localDbar χ z * Dq.logDerivMix k j z := hAs.add hBs
  rw [integral_add hAB hCs, integral_add hAs hBs]
  have hparts := integral_localDbar_mul_smooth χ (Dq.contDiffOn_sMix k j)
  have hpt2 : (fun z => χ z * localDbar (fun w => 2 * π * I * Dq.sMix k j w) z) =
      fun z => χ z * m.corrDensityMix k j i z := by
    funext z
    by_cases hz : z ∈ (Dq.Ω₀ : Set ℂ)
    · rw [Dq.localDbar_sMix k j hz]
    · have : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (χ.tsupport_subset h)
      simp [this]
  rw [hparts, hpt2]
  ring

include hZf in
/-- **The mixed residue identity**: `Σ_q ∫ ∂̄χ_q · ω_j ∂_k log θ(L_q − e) = −π δ_{jk}`. -/
theorem sum_integral_localDbar_logDeriv_mix (hD : ZeroDiscs.Disj D) (k j : κ) :
    ∑ q ∈ Zf, ∫ z, localDbar (D q).test z * (D q).logDerivMix k j z =
      -(π : ℂ) * (if j = k then 1 else 0) := by
  letI := S.fintype
  obtain ⟨P⟩ := exists_smoothChartPartition S
  set ρ : S.ι → ℂ → ℂ := fun i z => ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ)
  have hρc : ∀ i, ContinuousOn (ρ i) (S.chart i).target := fun i =>
    continuous_ofReal.comp_continuousOn
      ((P.toPartitionOfUnity i).continuous.comp_continuousOn (S.chart i).continuousOn_symm)
  have hint : ∀ i {h : ℂ → ℂ}, ContinuousOn h (S.chart i).target →
      IntegrableOn (fun z => ρ i z * h z) (S.chart i).target := fun i h hh =>
    integrableOn_target_of_vanishC i ((hρc i).mul hh) (isClosed_tsupport _).isCompact
      (P.subordinate i) fun z _ hz => by
        simp [ρ, image_eq_zero_of_notMem_tsupport hz]
  have hS := sum_integral_dbar_mul_holForm_eq_zero P (chartSmooth_re_F D Zf hZf hD k)
    (chartSmooth_im_F D Zf hZf hD k) (m.normalizedBasis j)
  have hpt : ∀ i, ∫ z in (S.chart i).target, ρ i z *
      (localDbar (Fk D Zf k ∘ (S.chart i).symm) z * (m.normalizedBasis j).1 i z) =
      (∫ z in (S.chart i).target, ρ i z * m.corrDensityMix k j i z) -
        ∑ q ∈ Zf, ∫ z in (S.chart i).target, ρ i z * cutDensityMix D q k j i z := by
    intro i
    rw [setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z hz => by
      rw [show (Fk D Zf k ∘ (S.chart i).symm) = fun w => Fk D Zf k ((S.chart i).symm w) from rfl,
        localDbar_F_mul_mix D Zf hZf hD k j hz, mul_sub, Finset.mul_sum]]
    have hcut : ∀ q ∈ Zf, IntegrableOn (fun z => ρ i z * cutDensityMix D q k j i z)
        (S.chart i).target := fun q hq => hint i (continuousOn_cutDensityMix D Zf hZf hD hq k j i)
    rw [integral_sub (hint i (m.corrDensityMix_continuousOn k j i))
      (integrable_finset_sum _ hcut), integral_finset_sum _ hcut]
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, Finset.sum_comm,
    m.sum_corrDensityMix_eq P.toChartPartition k j] at hS
  have hloc : ∑ q ∈ Zf, ∑ i, ∫ z in (S.chart i).target, ρ i z * cutDensityMix D q k j i z =
      ∑ q ∈ Zf, ∫ z, localDbar (D q).test z * (D q).logDerivMix k j z := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [sum_integral_cutDensityMix D Zf hZf P.toChartPartition hD hq k j,
      integral_cutDensityMix_chart D q k j]
  rw [hloc] at hS
  linear_combination -hS

end NondegChainMarking

end ArithCoh.Theta
