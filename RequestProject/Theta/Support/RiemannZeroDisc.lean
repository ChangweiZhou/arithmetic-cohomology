module

public import RequestProject.Theta.Support.RiemannLift
public import RequestProject.Theta.Support.RiemannBump
public import RequestProject.Theta.Support.RiemannGoodSet

/-!
# Riemann's theorem, layer R6 (data): chart discs around the zeros of `θ(AJ(·) − e)`

Plan step R6 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). For `e` in the good set, the zero set `Z`
of `θ(AJ(·) − e)` is finite (`finite_thetaZeros`). Around each zero `q` we choose, in the chosen
chart `i_q` at `q` with centre `c_q`:

* a radius `R_q` with `B(c_q, 2R_q) ⊆ target`, a holomorphic lift `L_q` of `AJ` on `B(c_q, 2R_q)` with
  `L_q′ = ω`, such that `c_q` is the only zero of `θ(L_q − e)` in the disc (`ZeroDisc`);
* the images `φ_q⁻¹ B(c_q, 2R_q)` pairwise disjoint (`exists_zeroDiscs`);
* a smooth bump `b_q`, `= 1` on `B̄(c_q, R_q/2)`, supported in `B̄(c_q, R_q)` (`ZeroDisc.bump`), and its
  transport `chartPull` to `M`.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter
open scoped Topology ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable (m : NondegChainMarking S κ) (p₀ : M)

/-- Chart data around a point `q` (a zero of `θ(AJ(·) − e)`). -/
structure ZeroDisc (e : κ → ℂ) (q : M) where
  R : ℝ
  R_pos : 0 < R
  L : ℂ → κ → ℂ
  ball_sub : Metric.ball (S.chart (atlasChartIdx S q) q) (2 * R) ⊆
    (S.chart (atlasChartIdx S q)).target
  lift : m.IsAJLiftChain p₀ (atlasChartIdx S q) (Metric.ball (S.chart (atlasChartIdx S q) q)
    (2 * R)) L
  deriv : ∀ w ∈ Metric.ball (S.chart (atlasChartIdx S q) q) (2 * R),
    HasDerivAt L (fun j => (m.normalizedBasis j).1 (atlasChartIdx S q) w) w
  isolated : ∀ w ∈ Metric.ball (S.chart (atlasChartIdx S q) q) (2 * R),
    w ≠ S.chart (atlasChartIdx S q) q → riemannTheta m.periodMatrix (L w - e) ≠ 0

variable {m p₀}

/-- One disc inside a prescribed neighbourhood. -/
theorem exists_zeroDisc (e : κ → ℂ) (he : e ∈ m.goodSet p₀) (q : M) {U : Set M}
    (hU : U ∈ 𝓝 q) : ∃ D : m.ZeroDisc p₀ e q,
      (S.chart (atlasChartIdx S q)).symm '' Metric.ball (S.chart (atlasChartIdx S q) q) (2 * D.R)
        ⊆ U := by
  set i := atlasChartIdx S q
  set c := S.chart i q
  have hq : q ∈ (S.chart i).source := mem_atlasChartIdx S q
  have hc : c ∈ (S.chart i).target := (S.chart i).map_source hq
  have hsc : (S.chart i).symm c = q := (S.chart i).left_inv hq
  obtain ⟨r₀, hr₀, L, hL, hLd⟩ := m.exists_isAJLiftChain_ball p₀ i hc
  have hiso := eventually_not_mem_thetaZeros (m := m) (p₀ := p₀) e
    (thetaPullbackOrderChain_ne_top e he q)
  rw [eventually_nhdsWithin_iff] at hiso
  have hsymm : ContinuousAt (S.chart i).symm c := (S.chart i).continuousAt_symm hc
  have h1 : ∀ᶠ w in 𝓝 c, (S.chart i).symm w ≠ q → (S.chart i).symm w ∉ m.thetaZeros p₀ e := by
    have := hsymm.eventually (hsc.symm ▸ hiso)
    filter_upwards [this] with w hw hne
    exact hw (by rw [hsc]; exact hne)
  have h2 : ∀ᶠ w in 𝓝 c, (S.chart i).symm w ∈ U := hsymm.eventually (hsc.symm ▸ hU)
  have h3 : ∀ᶠ w in 𝓝 c, w ∈ Metric.ball c r₀ := Metric.ball_mem_nhds c hr₀
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and h3)
  have hsub : Metric.ball c (2 * (ε / 2)) ⊆ Metric.ball c r₀ := by
    intro w hw
    rw [show 2 * (ε / 2) = ε by ring] at hw
    exact (hball w hw).2
  have hball' : ∀ w ∈ Metric.ball c (2 * (ε / 2)), _ := fun w hw =>
    hball w (by rwa [show 2 * (ε / 2) = ε by ring] at hw)
  have htar : Metric.ball c r₀ ⊆ (S.chart i).target := hL.subset_target
  refine ⟨⟨ε / 2, half_pos hε, L, hsub.trans htar, ?_, fun w hw => hLd w (hsub hw), ?_⟩, ?_⟩
  · exact ⟨Metric.isOpen_ball, hsub.trans htar, hL.differentiableOn.mono hsub,
      fun w hw => hL.mk_eq (hsub hw)⟩
  · intro w hw hwc
    have hwt : w ∈ (S.chart i).target := htar (hsub hw)
    have hne : (S.chart i).symm w ≠ q := by
      intro h
      apply hwc
      rw [← (S.chart i).right_inv hwt, h]
    have := (hball' w hw).1.1 hne
    rwa [Ne, hL.theta_eq_zero_iff e (hsub hw)]
  · rintro _ ⟨w, hw, rfl⟩
    exact (hball' w hw).1.2

/-- **Pairwise disjoint discs around all zeros.** -/
theorem exists_zeroDiscs (e : κ → ℂ) (he : e ∈ m.goodSet p₀) :
    ∃ D : ∀ q : M, m.ZeroDisc p₀ e q, ∀ q₁ ∈ m.thetaZeros p₀ e, ∀ q₂ ∈ m.thetaZeros p₀ e,
      q₁ ≠ q₂ → Disjoint
        ((S.chart (atlasChartIdx S q₁)).symm ''
          Metric.ball (S.chart (atlasChartIdx S q₁) q₁) (2 * (D q₁).R))
        ((S.chart (atlasChartIdx S q₂)).symm ''
          Metric.ball (S.chart (atlasChartIdx S q₂) q₂) (2 * (D q₂).R)) := by
  obtain ⟨U, hU, hdisj⟩ := (finite_thetaZeros (m := m) (p₀ := p₀) e he).t2_separation
  choose D hD using fun q => exists_zeroDisc (m := m) (p₀ := p₀) e he q
    ((hU q).2.mem_nhds (hU q).1)
  exact ⟨D, fun q₁ h₁ q₂ h₂ hne => (hdisj h₁ h₂ hne).mono (hD q₁) (hD q₂)⟩

namespace ZeroDisc

variable {e : κ → ℂ} {q : M} (D : m.ZeroDisc p₀ e q)

/-- The centre `c_q`. -/
abbrev c (_D : m.ZeroDisc p₀ e q) : ℂ := S.chart (atlasChartIdx S q) q

/-- The bump `= 1` on `B̄(c, R/2)`, supported in `B̄(c, R)`. -/
def bumpF : ContDiffBump D.c := ⟨D.R / 2, D.R, half_pos D.R_pos, half_lt_self D.R_pos⟩

/-- The bump as a real function. -/
def bump (z : ℂ) : ℝ := D.bumpF z

theorem contDiff_bump : ContDiff ℝ ∞ D.bump := D.bumpF.contDiff

theorem bump_eq_zero {z : ℂ} (hz : z ∉ Metric.closedBall D.c D.R) : D.bump z = 0 := by
  have : z ∉ tsupport D.bumpF := by rw [D.bumpF.tsupport_eq]; exact hz
  exact image_eq_zero_of_notMem_tsupport this

theorem bump_eq_one {z : ℂ} (hz : z ∈ Metric.closedBall D.c (D.R / 2)) : D.bump z = 1 :=
  D.bumpF.one_of_mem_closedBall hz

theorem closedBall_sub_ball : Metric.closedBall D.c D.R ⊆ Metric.ball D.c (2 * D.R) :=
  Metric.closedBall_subset_ball (by linarith [D.R_pos])

theorem closedBall_sub_target :
    Metric.closedBall D.c D.R ⊆ (S.chart (atlasChartIdx S q)).target :=
  D.closedBall_sub_ball.trans D.ball_sub

/-- The bump transported to `M`. -/
def bumpM : M → ℝ := chartPull (atlasChartIdx S q) D.bump

theorem chartSmooth_bumpM : ChartSmooth S D.bumpM :=
  chartSmooth_chartPull D.contDiff_bump (isCompact_closedBall _ _) D.closedBall_sub_target
    fun _ hz => D.bump_eq_zero hz

theorem bumpM_eq_zero {p : M}
    (hp : p ∉ (S.chart (atlasChartIdx S q)).symm '' Metric.closedBall D.c D.R) :
    D.bumpM p = 0 :=
  chartPull_eq_zero (fun _ hz => D.bump_eq_zero hz) hp

theorem isCompact_K :
    IsCompact ((S.chart (atlasChartIdx S q)).symm '' Metric.closedBall D.c D.R) :=
  isCompact_symm_image (isCompact_closedBall _ _) D.closedBall_sub_target

/-- `bumpM = 1` near `q`. -/
theorem bumpM_eventually_one : ∀ᶠ p in 𝓝 q, D.bumpM p = 1 := by
  set i := atlasChartIdx S q
  have hq : q ∈ (S.chart i).source := mem_atlasChartIdx S q
  have hb : ∀ᶠ p in 𝓝 q, S.chart i p ∈ Metric.closedBall D.c (D.R / 2) :=
    (S.chart i).continuousAt hq (Metric.closedBall_mem_nhds _ (half_pos D.R_pos))
  filter_upwards [hb, (S.chart i).open_source.mem_nhds hq] with p hp hps
  rw [bumpM, ← (S.chart i).left_inv hps, chartPull_symm ((S.chart i).map_source hps)]
  exact D.bump_eq_one hp

end ZeroDisc

end NondegChainMarking

end ArithCoh.Theta
