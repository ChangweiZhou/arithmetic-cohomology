module

public import RequestProject.Theta.Support.RiemannZeroSumLift

/-!
# Riemann's theorem, layers R10a/R11: a reduced zero divisor, and the trivial stabiliser of `Θ`

Plan steps R10 (first half) and R11 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`).

* Weighted local sums `locSum D q w e = Σ_l ∫ ∂̄χ_q w ω_l ∂_l log θ(L_q − e)`, equal to
  `−π Σ_{a ∈ Z_q(e)} ord_a w(a)` (`locSum_eq`) and holomorphic in `e` (`hasFDerivAt_locSum`);
* the counts `cntIn` of zeros in each disc are locally constant (`eventually_cntIn_eq`), and the number
  of distinct zeros is `Σ_q #Z_q(e)` (`card_thetaZeros_eq_sum`);
* **`exists_reduced`**: some `e` in the good set has a reduced zero divisor (all orders `1`). Take `e`
  maximising the number of distinct zeros: near it each disc carries one zero `a_q(e)` of fixed order
  `n_q`, so `T(e) = Σ_q n_q L_q(a_q(e))` and `id = DT = Σ_q n_q ω(c_q) ⊗ Da_q` has rank `≤ #Z`;
* **`theta_stabilizer`** (plan step R11, the field `theta_stabilizer` of `RiemannClassical`).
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

variable {m : NondegChainMarking S κ} {p₀ : M} {e₀ : κ → ℂ}

namespace ZeroDisc

variable {q : M} (Dq : m.ZeroDisc p₀ e₀ q)

/-- The weight `∂̄χ · w · ω_l`. -/
def gWw (w : ℂ → ℂ) (l : κ) (z : ℂ) : ℂ :=
  localDbar Dq.test z * (w z * (m.normalizedBasis l).1 (atlasChartIdx S q) z)

theorem tsupport_gWw (w : ℂ → ℂ) (l : κ) :
    tsupport (Dq.gWw w l) ⊆ tsupport (localDbar Dq.test) :=
  tsupport_mul_subset_left

theorem continuous_gWw {w : ℂ → ℂ} (hw : ContinuousOn w (Metric.ball Dq.c (2 * Dq.R))) (l : κ) :
    Continuous (Dq.gWw w l) := by
  have := continuous_smul_of_continuousAt_tsupport Dq.continuous_localDbar_test
    (φ := fun z => w z * (m.normalizedBasis l).1 (atlasChartIdx S q) z) fun z hz => by
      have hzB := Dq.tsupport_localDbar_test_sub_ball hz
      exact (hw.continuousAt (Metric.isOpen_ball.mem_nhds hzB)).mul
        ((Dq.holo_on_ball l).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hzB))
  simpa [smul_eq_mul] using this

theorem hasCompactSupport_gWw (w : ℂ → ℂ) (l : κ) : HasCompactSupport (Dq.gWw w l) :=
  Dq.hasCompactSupport_localDbar_test.mul_right

end ZeroDisc

variable (D : ∀ q : M, m.ZeroDisc p₀ e₀ q) (Zf : Finset M)
variable (hZf : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e₀)

/-- The weighted local sum in the disc of `q`. -/
def locSum (q : M) (w : ℂ → ℂ) (e : κ → ℂ) : ℂ :=
  ∑ l, ∫ z, (D q).gWw w l z * thetaLogDeriv m.periodMatrix ((D q).L z - e) (Pi.single l 1)

include hZf in
theorem integrable_gWw_mul (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) {q : M}
    (hq : q ∈ Zf) {w : ℂ → ℂ} (hw : ContinuousOn w (Metric.ball (D q).c (2 * (D q).R))) (l : κ) :
    Integrable fun z => (D q).gWw w l z *
      thetaLogDeriv m.periodMatrix ((D q).L z - e) (Pi.single l 1) := by
  have hc := continuous_smul_of_continuousAt_tsupport ((D q).continuous_gWw hw l)
    (φ := fun z => thetaLogDeriv m.periodMatrix ((D q).L z - e) (Pi.single l 1)) fun z hz => by
      have hz' := (D q).tsupport_gWw w l hz
      have hzB := (D q).tsupport_localDbar_test_sub_ball hz'
      have hθ := theta_ne_zero_of_mem_tsupport hZf hD he hq hz'
      exact (differentiableAt_thetaLogDeriv hθ _).continuousAt.comp
        (f := fun z => (D q).L z - e) (((D q).continuousAt_L hzB).sub continuousAt_const)
  simp only [smul_eq_mul] at hc
  exact hc.integrable_of_hasCompactSupport ((D q).hasCompactSupport_gWw w l).mul_right

include hZf in
/-- **The weighted argument principle in one disc**. -/
theorem locSum_eq (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) {q : M}
    (hq : q ∈ Zf) {w : ℂ → ℂ} (hw : AnalyticOnNhd ℂ w (Metric.ball (D q).c (2 * (D q).R))) :
    locSum D q w e = -(π : ℂ) * ∑ a ∈ zerosIn D he.1 q,
      (analyticOrderNatAt (fun z => riemannTheta m.periodMatrix ((D q).L z - e)) a : ℂ) * w a := by
  have hPΩ : ∀ a ∈ zerosIn D he.1 q, a ∈ ((D q).Ω₀ : Set ℂ) := fun a ha =>
    ((mem_zerosIn D he.1 q).1 ha).1
  have hhalf : ∀ a ∈ zerosIn D he.1 q, a ∈ Metric.ball (D q).c ((D q).R / 2) := fun a ha =>
    mem_ball_half_of_theta_eq_zero D Zf hZf hD he.2 hq ((mem_zerosIn D he.1 q).1 ha).1
      ((mem_zerosIn D he.1 q).1 ha).2
  have hχ1 : ∀ a ∈ zerosIn D he.1 q, ∀ᶠ z in 𝓝 a, (D q).test z = 1 := by
    intro a ha
    filter_upwards [Metric.isOpen_ball.mem_nhds (hhalf a ha)] with z hz
    rw [ZeroDisc.test_apply, (D q).bump_eq_one (Metric.ball_subset_closedBall hz), ofReal_one]
  have hf : AnalyticOnNhd ℂ (fun w => riemannTheta m.periodMatrix ((D q).L w - e)) (D q).Ω₀ :=
    fun z hz => (D q).lift.analyticAt_theta e hz
  have h := integral_localDbar_mul_logDeriv (D q).test hPΩ hχ1 hf hw
    (fun z hz h0 => (mem_zerosIn D he.1 q).2 ⟨hz, h0⟩)
    (fun a ha => analyticOrderAt_ne_top_zeros D he.1 q (hPΩ a ha))
  rw [locSum, ← integral_finset_sum _ fun l _ =>
    integrable_gWw_mul D Zf hZf hD he hq hw.continuousOn l, ← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  by_cases h0 : localDbar (D q).test z = 0
  · simp [ZeroDisc.gWw, h0]
  have hzB := ((D q).mem_of_localDbar_test_ne h0).1
  rw [((D q).lift.hasDerivAt_theta (D q).deriv e hzB).deriv,
    clm_apply_eq_sum_single, mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [ZeroDisc.gWw, thetaLogDeriv]
  ring

include hZf in
/-- **Weighted local sums are holomorphic in `e`.** -/
theorem hasFDerivAt_locSum (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf)
    {q : M} (hq : q ∈ Zf) {w : ℂ → ℂ} (hw : ContinuousOn w (Metric.ball (D q).c (2 * (D q).R))) :
    DifferentiableAt ℂ (locSum D q w) e := by
  unfold locSum
  refine DifferentiableAt.fun_sum fun l _ => ?_
  exact (hasFDerivAt_integral_mul_comp_sub ((D q).continuous_gWw hw l)
    ((D q).hasCompactSupport_gWw w l)
    Metric.isOpen_ball (((D q).tsupport_gWw w l).trans (D q).tsupport_localDbar_test_sub_ball)
    (D q).lift.differentiableOn.continuousOn
    (isOpen_ne_fun (riemannTheta_continuous m.isSiegel.2) continuous_const)
    ((contDiffOn_thetaLogDeriv m.isSiegel.2 (Pi.single l 1)).of_le (by simp))
    fun z hz => theta_ne_zero_of_mem_tsupport hZf hD he hq ((D q).tsupport_gWw w l hz)).differentiableAt

/-! ### Counting zeros disc by disc -/

include hZf in
/-- **The distinct zeros are distributed over the discs.** -/
theorem card_thetaZeros_eq_sum (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) :
    (finite_thetaZeros (m := m) (p₀ := p₀) e he.1).toFinset.card =
      ∑ q ∈ Zf, (zerosIn D he.1 q).card := by
  classical
  set φs : M → ℂ → M := fun q => (S.chart (atlasChartIdx S q)).symm
  set img : M → Finset M := fun q => (zerosIn D he.1 q).image (φs q)
  have hinj : ∀ q, Set.InjOn (φs q) (zerosIn D he.1 q) := by
    intro q a ha b hb hab
    have ha' := (D q).ball_sub ((mem_zerosIn D he.1 q).1 ha).1
    have hb' := (D q).ball_sub ((mem_zerosIn D he.1 q).1 hb).1
    have := congrArg (S.chart (atlasChartIdx S q)) hab
    simp only [φs] at this
    rwa [(S.chart _).right_inv ha', (S.chart _).right_inv hb'] at this
  have hdisj : (Zf : Set M).PairwiseDisjoint img := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp1
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hp2
    exact (hD q₁ ((hZf q₁).1 hq₁) q₂ ((hZf q₂).1 hq₂) hne).ne_of_mem
      ⟨a, ((mem_zerosIn D he.1 q₁).1 ha).1, rfl⟩ ⟨b, ((mem_zerosIn D he.1 q₂).1 hb).1, hba⟩ rfl
  have hunion : Zf.biUnion img = (finite_thetaZeros (m := m) (p₀ := p₀) e he.1).toFinset := by
    ext p
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨q, -, hp⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact ((D q).lift.theta_eq_zero_iff e ((mem_zerosIn D he.1 q).1 ha).1).1
        ((mem_zerosIn D he.1 q).1 ha).2
    · intro hp
      obtain ⟨q, hq, w, hw, rfl⟩ := he.2 p hp
      have hwB := (D q).ball_half_sub hw
      refine ⟨q, hq, Finset.mem_image.2 ⟨w, (mem_zerosIn D he.1 q).2 ⟨hwB, ?_⟩, rfl⟩⟩
      exact ((D q).lift.theta_eq_zero_iff e hwB).2 hp
  rw [← hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun q _ => Finset.card_image_of_injOn (hinj q)

/-- The number of zeros (with multiplicity) in the disc of `q`. -/
def cntIn {e : κ → ℂ} (he : e ∈ m.goodSet p₀) (q : M) : ℕ :=
  ∑ a ∈ zerosIn D he q, analyticOrderNatAt (fun z => riemannTheta m.periodMatrix ((D q).L z - e)) a

include hZf in
theorem locSum_one (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) {q : M}
    (hq : q ∈ Zf) : locSum D q (fun _ => 1) e = -(π : ℂ) * (cntIn D he.1 q : ℂ) := by
  rw [locSum_eq D Zf hZf hD he hq (fun _ _ => analyticAt_const), cntIn]
  push_cast
  simp

theorem nat_eq_of_norm_lt {a b : ℕ} (h : ‖(a : ℂ) - b‖ < 1) : a = b := by
  by_contra hab
  have h1 : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hab))
    exact_mod_cast this
  have h2 : ‖(a : ℂ) - b‖ = |(a : ℝ) - b| := by
    have : ((a : ℂ) - b) = (((a : ℝ) - b : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  linarith

include hZf in
/-- **The count in each disc is locally constant** (Hurwitz). -/
theorem eventually_cntIn_eq (hD : ZeroDiscs.Disj D) (he₀ : e₀ ∈ m.goodSet p₀) {q : M}
    (hq : q ∈ Zf) :
    ∀ᶠ e in 𝓝 e₀, e ∈ tubeSet D Zf ∧ ∀ he : e ∈ m.goodSet p₀, cntIn D he q = cntIn D he₀ q := by
  have he₀' := mem_tubeSet_self D Zf hZf he₀
  have hc : ContinuousAt (locSum D q (fun _ => 1)) e₀ :=
    (hasFDerivAt_locSum D Zf hZf hD he₀' hq continuousOn_const).continuousAt
  have hπ : 0 < π := Real.pi_pos
  have hev := hc.eventually (Metric.ball_mem_nhds (locSum D q (fun _ => 1) e₀) hπ)
  filter_upwards [tubeSet_mem_nhds D Zf hZf he₀, hev] with e he hball
  refine ⟨he, fun he' => nat_eq_of_norm_lt ?_⟩
  rw [dist_eq_norm, locSum_one D Zf hZf hD he hq,
    locSum_one D Zf hZf hD he₀' hq, ← mul_sub, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hπ.le] at hball
  have : π * ‖(cntIn D he.1 q : ℂ) - cntIn D he₀ q‖ < π * 1 := by rw [mul_one]; exact hball
  exact lt_of_mul_lt_mul_left this hπ.le

include hZf in
theorem center_mem_zerosIn {q : M} (hq : q ∈ Zf) (he₀ : e₀ ∈ m.goodSet p₀) :
    (D q).c ∈ zerosIn D he₀ q := by
  have hcB : (D q).c ∈ Metric.ball (D q).c (2 * (D q).R) :=
    Metric.mem_ball_self (by linarith [(D q).R_pos])
  refine (mem_zerosIn D he₀ q).2 ⟨hcB, ?_⟩
  rw [(D q).lift.theta_eq_zero_iff e₀ hcB, (S.chart _).left_inv (mem_atlasChartIdx S q)]
  exact (hZf q).1 hq

theorem analyticOrderNatAt_pos_of_mem_zerosIn {e : κ → ℂ} (he : e ∈ m.goodSet p₀) {q : M}
    {a : ℂ} (ha : a ∈ zerosIn D he q) :
    0 < analyticOrderNatAt (fun z => riemannTheta m.periodMatrix ((D q).L z - e)) a := by
  have haB := ((mem_zerosIn D he q).1 ha).1
  have hfin := analyticOrderAt_ne_top_zeros D he q haB
  have hne : analyticOrderAt (fun z => riemannTheta m.periodMatrix ((D q).L z - e)) a ≠ 0 :=
    ((D q).lift.analyticAt_theta e haB).analyticOrderAt_ne_zero.2 ((mem_zerosIn D he q).1 ha).2
  rw [← Nat.cast_analyticOrderNatAt hfin] at hne
  exact Nat.pos_of_ne_zero (by exact_mod_cast hne)

include hZf in
theorem one_le_cntIn {q : M} (hq : q ∈ Zf) (he₀ : e₀ ∈ m.goodSet p₀) : 1 ≤ cntIn D he₀ q :=
  (analyticOrderNatAt_pos_of_mem_zerosIn D he₀ (center_mem_zerosIn D Zf hZf hq he₀)).trans_le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (center_mem_zerosIn D Zf hZf hq he₀))

/-! ### A reduced zero divisor -/

theorem sum_toNat_order_eq_genus (e : κ → ℂ) (he : e ∈ m.goodSet p₀) :
    ∑ p ∈ (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset,
      (m.thetaPullbackOrderChain p₀ e p).toNat = genus S := by
  have h := sum_thetaPullbackOrderChain_eq_genus (m := m) (p₀ := p₀) e he
  have hfin : ∀ q, m.thetaPullbackOrderChain p₀ e q =
      ((m.thetaPullbackOrderChain p₀ e q).toNat : ℕ∞) := fun q =>
    (ENat.coe_toNat (thetaPullbackOrderChain_ne_top e he q)).symm
  rw [Finset.sum_congr rfl fun q _ => hfin q] at h
  exact_mod_cast h

theorem one_le_toNat_order {e : κ → ℂ} (he : e ∈ m.goodSet p₀) {p : M}
    (hp : p ∈ m.thetaZeros p₀ e) : 1 ≤ (m.thetaPullbackOrderChain p₀ e p).toNat := by
  rw [Nat.one_le_iff_ne_zero, Ne, ENat.toNat_eq_zero, not_or]
  exact ⟨fun h => ((thetaPullbackOrderChain_eq_zero_iff e p).1 h) hp,
    thetaPullbackOrderChain_ne_top e he p⟩

open scoped Classical in
variable (m p₀) in
/-- The number of distinct zeros of `θ(AJ(·) − e)`. -/
def nZeros (e : κ → ℂ) : ℕ :=
  if he : e ∈ m.goodSet p₀ then (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset.card else 0

theorem nZeros_le_genus (e : κ → ℂ) : m.nZeros p₀ e ≤ genus S := by
  unfold nZeros
  split_ifs with he
  · rw [← sum_toNat_order_eq_genus e he, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp => one_le_toNat_order he ((Set.Finite.mem_toFinset _).1 hp)
  · exact Nat.zero_le _

/-- **Some `e` in the good set has a reduced zero divisor.** -/
theorem exists_reduced :
    ∃ e ∈ m.goodSet p₀, ∀ p ∈ m.thetaZeros p₀ e, m.thetaPullbackOrderChain p₀ e p = 1 := by
  classical
  set Sset : Set ℕ := {n | ∃ e ∈ m.goodSet p₀, m.nZeros p₀ e = n}
  have hne : Sset.Nonempty := by
    obtain ⟨e, he⟩ := (m.dense_goodSet p₀).nonempty
    exact ⟨_, e, he, rfl⟩
  have hbdd : BddAbove Sset := ⟨genus S, by rintro _ ⟨e, _, rfl⟩; exact nZeros_le_genus e⟩
  obtain ⟨e₁, he₁, hN₁⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ e ∈ m.goodSet p₀, m.nZeros p₀ e ≤ m.nZeros p₀ e₁ := fun e he =>
    hN₁ ▸ le_csSup hbdd ⟨e, he, rfl⟩
  refine ⟨e₁, he₁, ?_⟩
  obtain ⟨D, hD⟩ := exists_zeroDiscs (m := m) (p₀ := p₀) e₁ he₁
  set Zf := (finite_thetaZeros (m := m) (p₀ := p₀) e₁ he₁).toFinset
  have hZf : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e₁ := fun p => Set.Finite.mem_toFinset _
  have hD' : ZeroDiscs.Disj D := hD
  set n : M → ℕ := fun q => cntIn D he₁ q
  have hn1 : ∀ q ∈ Zf, 1 ≤ n q := fun q hq => one_le_cntIn D Zf hZf hq he₁
  -- (1) near `e₁` each disc carries exactly one zero
  have hone : ∀ e (he : e ∈ tubeSet D Zf), (∀ q ∈ Zf, cntIn D he.1 q = n q) →
      ∀ q ∈ Zf, (zerosIn D he.1 q).card = 1 := by
    intro e he hc
    have hpos : ∀ q ∈ Zf, 1 ≤ (zerosIn D he.1 q).card := by
      intro q hq
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
      intro h0
      have := hn1 q hq
      rw [← hc q hq, cntIn, h0, Finset.sum_empty] at this
      omega
    have hsum : ∑ q ∈ Zf, (zerosIn D he.1 q).card ≤ ∑ q ∈ Zf, 1 := by
      rw [← card_thetaZeros_eq_sum D Zf hZf hD' he, ← Finset.card_eq_sum_ones]
      have := hmax e he.1
      simp only [nZeros, dif_pos he.1, dif_pos he₁] at this
      exact this
    have := (Finset.sum_eq_sum_iff_of_le hpos).1 (le_antisymm (Finset.sum_le_sum hpos) hsum)
    exact fun q hq => (this q hq).symm
  -- (2) the zero as a holomorphic function of `e`
  set A : M → (κ → ℂ) → ℂ := fun q e => locSum D q id e / (-(π : ℂ) * n q)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : ∀ e (he : e ∈ tubeSet D Zf), (∀ q ∈ Zf, cntIn D he.1 q = n q) → ∀ q ∈ Zf,
      A q e ∈ zerosIn D he.1 q ∧ ∀ w : ℂ → ℂ,
        AnalyticOnNhd ℂ w (Metric.ball (D q).c (2 * (D q).R)) →
          locSum D q w e = -(π : ℂ) * n q * w (A q e) := by
    intro e he hc q hq
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hone e he hc q hq)
    have hcnt : n q = analyticOrderNatAt (fun z => riemannTheta m.periodMatrix ((D q).L z - e)) a := by
      rw [← hc q hq, cntIn, ha, Finset.sum_singleton]
    have hloc : ∀ w : ℂ → ℂ, AnalyticOnNhd ℂ w (Metric.ball (D q).c (2 * (D q).R)) →
        locSum D q w e = -(π : ℂ) * n q * w a := by
      intro w hw
      rw [locSum_eq D Zf hZf hD' he hq hw, ha, Finset.sum_singleton, hcnt]
      ring
    have hnq : (n q : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (hn1 q hq))
    have hAa : A q e = a := by
      simp only [A]
      rw [hloc id analyticOnNhd_id]
      field_simp
      simp
    rw [hAa, ha]
    exact ⟨Finset.mem_singleton_self a, hloc⟩
  -- (3) `T(e) = Σ_q n_q L_q(a_q(e))` near `e₁`
  have hcnt_ev : ∀ᶠ e in 𝓝 e₁, ∀ q ∈ Zf, e ∈ tubeSet D Zf ∧
      ∀ he : e ∈ m.goodSet p₀, cntIn D he q = cntIn D he₁ q :=
    (eventually_all_finset Zf).2 fun q hq => eventually_cntIn_eq D Zf hZf hD' he₁ hq
  have he₁t := mem_tubeSet_self D Zf hZf he₁
  have hc₁ : ∀ q ∈ Zf, cntIn D he₁t.1 q = n q := fun q _ => rfl
  have hTeq : zeroSumT D Zf =ᶠ[𝓝 e₁] fun e => ∑ q ∈ Zf, (n q : ℂ) • (D q).L (A q e) := by
    filter_upwards [hcnt_ev, tubeSet_mem_nhds D Zf hZf he₁] with e hce he
    have hc : ∀ q ∈ Zf, cntIn D he.1 q = n q := fun q hq => (hce q hq).2 he.1
    funext j
    have hL : ∀ q, AnalyticOnNhd ℂ (fun z => (D q).L z j) (Metric.ball (D q).c (2 * (D q).R)) :=
      fun q z hz => ((differentiableOn_pi.1 (D q).lift.differentiableOn j).analyticAt
        (Metric.isOpen_ball.mem_nhds hz))
    have h1 : zeroSumT D Zf e j = -(π : ℂ)⁻¹ * ∑ q ∈ Zf, locSum D q (fun z => (D q).L z j) e := rfl
    rw [h1, Finset.sum_congr rfl fun q hq => (key e he hc q hq).2 _ (hL q), Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    field_simp
  -- (4) differentiate at `e₁`
  have hAd : ∀ q ∈ Zf, HasFDerivAt (A q) (fderiv ℂ (A q) e₁) e₁ := fun q hq => by
    have h := (hasFDerivAt_locSum D Zf hZf hD' he₁t hq (w := id) continuousOn_id).const_mul
      (-(π : ℂ) * n q)⁻¹
    have hfun : A q = fun e => (-(π : ℂ) * n q)⁻¹ * locSum D q id e := by
      funext e; simp only [A, div_eq_inv_mul]
    rw [hfun]
    exact h.hasFDerivAt
  set ωv : M → κ → ℂ := fun q l => (m.normalizedBasis l).1 (atlasChartIdx S q) (A q e₁)
  have hLd : ∀ q ∈ Zf, HasFDerivAt (fun e => (D q).L (A q e))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (ωv q)).comp (fderiv ℂ (A q) e₁)) e₁ := by
    intro q hq
    have hmem := (key e₁ he₁t hc₁ q hq).1
    have hB := ((mem_zerosIn D he₁t.1 q).1 hmem).1
    exact ((D q).deriv _ hB).hasFDerivAt.comp e₁ (hAd q hq)
  have hsumd := HasFDerivAt.fun_sum (u := Zf) fun q hq => (hLd q hq).const_smul (n q : ℂ)
  have hid := (hasFDerivAt_zeroSumT D Zf hZf hD' he₁).unique (hsumd.congr_of_eventuallyEq hTeq)
  -- (5) rank: `id` factors through `span {ω_q}`
  have hspan : Submodule.span ℂ ((Zf.image ωv : Finset (κ → ℂ)) : Set (κ → ℂ)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hv : v = ∑ q ∈ Zf, ((n q : ℂ) * fderiv ℂ (A q) e₁ v) • ωv q := by
      have := congrArg (fun L : (κ → ℂ) →L[ℂ] (κ → ℂ) => L v) hid
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply] at this
      refine this.trans (Finset.sum_congr rfl fun q _ => ?_)
      rw [smul_smul]
    rw [hv]
    exact Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem ωv hq)))
  have hrank : genus S ≤ Zf.card := by
    have h1 := finrank_span_finset_le_card (R := ℂ) (Zf.image ωv)
    rw [Set.finrank, hspan, finrank_top, Module.finrank_fintype_fun_eq_card,
      m.card_eq_genus] at h1
    exact h1.trans Finset.card_image_le
  -- (6) all orders are `1`
  have hsum := sum_toNat_order_eq_genus (m := m) (p₀ := p₀) e₁ he₁
  have hle : ∀ p ∈ Zf, 1 ≤ (m.thetaPullbackOrderChain p₀ e₁ p).toNat := fun p hp =>
    one_le_toNat_order he₁ ((hZf p).1 hp)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) (by
    rw [hsum, ← Finset.card_eq_sum_ones]; exact hrank))
  intro p hp
  have h1 := (heq p ((hZf p).2 hp)).symm
  rw [← ENat.coe_toNat (thetaPullbackOrderChain_ne_top e₁ he₁ p), h1]
  rfl

/-! ### The trivial stabiliser of `Θ` -/

variable (m) in
/-- **The stabiliser of `Θ` is trivial** (plan step R11; the field `theta_stabilizer` of
`RiemannClassical`). -/
theorem theta_stabilizer (p₀ : M) (t : Jac m.periodMatrix)
    (ht : ∀ x, x ∈ thetaDivisor m.periodMatrix ↔ x + t ∈ thetaDivisor m.periodMatrix) : t = 0 := by
  classical
  obtain ⟨e, he, hred⟩ := exists_reduced (m := m) (p₀ := p₀)
  obtain ⟨τ, rfl⟩ := Jac.mk_surjective _ t
  set e' := e - τ
  have hZ : ∀ p, p ∈ m.thetaZeros p₀ e' ↔ p ∈ m.thetaZeros p₀ e := by
    intro p
    rw [mem_thetaZeros, mem_thetaZeros, ht (m.abelJacobi p₀ p - Jac.mk _ e)]
    have : m.abelJacobi p₀ p - Jac.mk _ e' = m.abelJacobi p₀ p - Jac.mk _ e + Jac.mk _ τ := by
      simp only [e', map_sub]; abel
    rw [this]
  have he' : e' ∈ m.goodSet p₀ := by
    obtain ⟨p, hp⟩ := he
    exact ⟨p, fun h => hp ((hZ p).1 h)⟩
  have hfs : (finite_thetaZeros (m := m) (p₀ := p₀) e' he').toFinset =
      (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset := by
    ext p; simp only [Set.Finite.mem_toFinset]; exact hZ p
  -- all orders at `e'` are `1`
  have hcard : (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset.card = genus S := by
    rw [← sum_toNat_order_eq_genus e he, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hred p ((Set.Finite.mem_toFinset _).1 hp)]
    rfl
  have hle : ∀ p ∈ (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset,
      1 ≤ (m.thetaPullbackOrderChain p₀ e' p).toNat := fun p hp =>
    one_le_toNat_order he' ((hZ p).2 ((Set.Finite.mem_toFinset _).1 hp))
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by
    rw [← Finset.card_eq_sum_ones, hcard, ← hfs, sum_toNat_order_eq_genus e' he'])
  have hord : ∀ p, m.thetaPullbackOrderChain p₀ e' p = m.thetaPullbackOrderChain p₀ e p := by
    intro p
    by_cases hp : p ∈ m.thetaZeros p₀ e
    · have h1 := (heq p ((Set.Finite.mem_toFinset _).2 hp)).symm
      rw [hred p hp, ← ENat.coe_toNat (thetaPullbackOrderChain_ne_top e' he' p), h1]
      rfl
    · rw [(thetaPullbackOrderChain_eq_zero_iff e' p).2 (fun h => hp ((hZ p).1 h)),
        (thetaPullbackOrderChain_eq_zero_iff e p).2 hp]
  have hsum : m.ajSum p₀ (zeroDivisor e' he') = m.ajSum p₀ (zeroDivisor e he) := by
    rw [ajSum_zeroDivisor_eq_sum, ajSum_zeroDivisor_eq_sum, hfs]
    exact Finset.sum_congr rfl fun p _ => by rw [hord p]
  rw [ajSum_zeroDivisor, ajSum_zeroDivisor, sub_left_inj] at hsum
  have : Jac.mk m.periodMatrix e - Jac.mk m.periodMatrix τ = Jac.mk m.periodMatrix e := by
    rw [← map_sub]; exact hsum
  rwa [sub_eq_self] at this

end NondegChainMarking

end ArithCoh.Theta
