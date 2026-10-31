module

public import RequestProject.Theta.Support.RiemannZeroSumConst
public import RequestProject.Theta.Support.RiemannZeroSumMix
public import RequestProject.Theta.Support.RiemannParamInt

/-!
# Riemann's theorem, layers R4/R7: the local zero-sum lift and `AJ(D_e) = [e] − κ₀`

Plan steps R4/R7 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). Fix `e₀` in the good set, disjoint zero
discs `D q` around the zeros `q ∈ Z(e₀)` (`exists_zeroDiscs`), with bumps `χ_q`.

* **`eventually_thetaZeros_subset`** (tube lemma): for `e` near `e₀` every zero of `θ(AJ(·) − e)` lies in
  some inner disc `φ_q⁻¹ B(c_q, R_q/2)`;
* `zeroSumT`: `T_j(e) = −π⁻¹ Σ_q Σ_l ∫ ∂̄χ_q L_{q,j} ω_l · ∂_l log θ(L_q − e)` — by the argument principle
  `T(e) = Σ_q Σ_{a} ord_a L_q(a)` is a lift of `AJ(D_e)` (**`mk_zeroSumT`**);
* `T` is holomorphic near `e₀` (differentiation under the integral), and **`hasFDerivAt_zeroSumT`**:
  `DT(e₀) = id`, by the symmetry `∂_k ∂_l log θ = ∂_l ∂_k log θ`, integration by parts and the mixed
  residue identity `Σ_q ∫ ∂̄χ_q ω_j ∂_k log θ(L_q − e₀) = −π δ_{jk}`;
* **`hasZeroSumLift`**, **`exists_ajSum_zeroDivisor_eq'`** (`AJ(D_e) = [e] − κ₀` on the good set) and
  **`jacobi_inversion`** (plan step R8).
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

/-- The inner disc `φ_q⁻¹ B(c_q, R_q/2)` on `M`. -/
def inner : Set M := (S.chart (atlasChartIdx S q)).symm '' Metric.ball Dq.c (Dq.R / 2)

/-- The disc `φ_q⁻¹ B(c_q, 2R_q)` on `M`. -/
def outer : Set M := (S.chart (atlasChartIdx S q)).symm '' Metric.ball Dq.c (2 * Dq.R)

theorem ball_half_sub : Metric.ball Dq.c (Dq.R / 2) ⊆ Metric.ball Dq.c (2 * Dq.R) :=
  Metric.ball_subset_ball (by linarith [Dq.R_pos])

theorem isOpen_inner : IsOpen Dq.inner :=
  (S.chart _).isOpen_image_symm_of_subset_target Metric.isOpen_ball
    (Dq.ball_half_sub.trans Dq.ball_sub)

theorem inner_sub_outer : Dq.inner ⊆ Dq.outer := image_mono Dq.ball_half_sub

theorem mem_inner_self : q ∈ Dq.inner :=
  ⟨_, Metric.mem_ball_self (half_pos Dq.R_pos), (S.chart _).left_inv (mem_atlasChartIdx S q)⟩

/-- `∂̄χ` lives on the annulus `R/2 ≤ |z − c| ≤ R`. -/
theorem tsupport_localDbar_test :
    tsupport (localDbar Dq.test) ⊆ Metric.closedBall Dq.c Dq.R ∩ (Metric.ball Dq.c (Dq.R / 2))ᶜ := by
  refine closure_minimal (fun z hz => ?_)
    (Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl)
  refine ⟨by_contra fun h => hz (Dq.localDbar_test_eq_zero_of_not_mem h), fun hb => hz ?_⟩
  refine (ArithCoh.Archimedean.complexFibreRR_localDbar_eventually_zero Dq.test ?_).self_of_nhds
  filter_upwards [Metric.isOpen_ball.mem_nhds hb] with w hw
  rw [test_apply, Dq.bump_eq_one (Metric.ball_subset_closedBall hw), ofReal_one]

theorem tsupport_localDbar_test_sub_ball :
    tsupport (localDbar Dq.test) ⊆ Metric.ball Dq.c (2 * Dq.R) := fun _ hz =>
  Dq.closedBall_sub_ball (Dq.tsupport_localDbar_test hz).1

theorem tsupport_test_sub_ball : tsupport Dq.test ⊆ Metric.ball Dq.c (2 * Dq.R) :=
  Dq.test.tsupport_subset

end ZeroDisc

/-! ### The tube lemma -/

variable (D : ∀ q : M, m.ZeroDisc p₀ e₀ q) (Zf : Finset M)
variable (hZf : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e₀)

include hZf in
/-- **Tube lemma**: for `e` near `e₀`, every zero of `θ(AJ(·) − e)` lies in an inner disc. -/
theorem eventually_thetaZeros_subset :
    ∀ᶠ e in 𝓝 e₀, ∀ p ∈ m.thetaZeros p₀ e, ∃ q ∈ Zf, p ∈ (D q).inner := by
  set O : Set M := ⋃ q ∈ Zf, (D q).inner
  have hO : IsOpen O := isOpen_biUnion fun q _ => (D q).isOpen_inner
  have hK : IsCompact Oᶜ := hO.isClosed_compl.isCompact
  have hC : IsClosed {x : (κ → ℂ) × M |
      m.abelJacobi p₀ x.2 - Jac.mk _ x.1 ∈ thetaDivisor m.periodMatrix} :=
    (thetaDivisor_isClosed m.isSiegel).preimage
      (((continuous_abelJacobi m p₀).comp continuous_snd).sub
        ((Jac.continuous_mk _).comp continuous_fst))
  have h := hK.eventually_forall_of_forall_eventually (x₀ := e₀)
    (P := fun e p => p ∉ m.thetaZeros p₀ e) fun p hp => by
      have hp' : p ∉ m.thetaZeros p₀ e₀ := fun hz =>
        hp (mem_biUnion ((hZf p).2 hz) (D p).mem_inner_self)
      exact hC.isOpen_compl.mem_nhds hp'
  filter_upwards [h] with e he p hp
  by_contra hno
  push_neg at hno
  exact he p (fun hpO => by
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hpO
    exact hno q hq hpq) hp

include hZf in
/-- Zeros in the outer disc of `q` are in its inner disc. -/
theorem mem_ball_half_of_theta_eq_zero (hD : ZeroDiscs.Disj D) {e : κ → ℂ}
    (htube : ∀ p ∈ m.thetaZeros p₀ e, ∃ q ∈ Zf, p ∈ (D q).inner) {q : M} (hq : q ∈ Zf)
    {z : ℂ} (hz : z ∈ Metric.ball (D q).c (2 * (D q).R))
    (h0 : riemannTheta m.periodMatrix ((D q).L z - e) = 0) :
    z ∈ Metric.ball (D q).c ((D q).R / 2) := by
  set i := atlasChartIdx S q
  have hp : (S.chart i).symm z ∈ m.thetaZeros p₀ e := ((D q).lift.theta_eq_zero_iff e hz).1 h0
  obtain ⟨q', hq', w, hw, hwz⟩ := htube _ hp
  by_cases hqq : q' = q
  · subst hqq
    have hwt : w ∈ (S.chart i).target := (D q').ball_sub ((D q').ball_half_sub hw)
    have hzt : z ∈ (S.chart i).target := (D q').ball_sub hz
    have : w = z := by
      have := congrArg (S.chart i) hwz
      rwa [(S.chart i).right_inv hwt, (S.chart i).right_inv hzt] at this
    exact this ▸ hw
  · exfalso
    exact (hD q' ((hZf q').1 hq') q ((hZf q).1 hq) hqq).ne_of_mem
      ((D q').inner_sub_outer ⟨w, hw, hwz⟩) ⟨z, hz, rfl⟩ rfl

/-- The neighbourhood of `e₀` on which everything below holds. -/
def tubeSet : Set (κ → ℂ) :=
  {e | e ∈ m.goodSet p₀ ∧ ∀ p ∈ m.thetaZeros p₀ e, ∃ q ∈ Zf, p ∈ (D q).inner}

include hZf in
theorem tubeSet_mem_nhds (he₀ : e₀ ∈ m.goodSet p₀) : tubeSet D Zf ∈ 𝓝 e₀ :=
  Filter.Eventually.and ((m.isOpen_goodSet p₀).mem_nhds he₀) (eventually_thetaZeros_subset D Zf hZf)

/-! ### Zeros in one disc and the argument principle -/

theorem finite_zerosIn {e : κ → ℂ} (he : e ∈ m.goodSet p₀) (q : M) :
    {z ∈ Metric.ball (D q).c (2 * (D q).R) | riemannTheta m.periodMatrix ((D q).L z - e) = 0}.Finite := by
  refine ((finite_thetaZeros (m := m) (p₀ := p₀) e he).image (S.chart (atlasChartIdx S q))).subset ?_
  rintro z ⟨hz, h0⟩
  refine ⟨(S.chart (atlasChartIdx S q)).symm z, ((D q).lift.theta_eq_zero_iff e hz).1 h0, ?_⟩
  exact (S.chart _).right_inv ((D q).ball_sub hz)

/-- The zeros of `θ(L_q − e)` in the disc of `q`. -/
def zerosIn {e : κ → ℂ} (he : e ∈ m.goodSet p₀) (q : M) : Finset ℂ :=
  (finite_zerosIn D he q).toFinset

theorem mem_zerosIn {e : κ → ℂ} (he : e ∈ m.goodSet p₀) (q : M) {z : ℂ} :
    z ∈ zerosIn D he q ↔ z ∈ Metric.ball (D q).c (2 * (D q).R) ∧
      riemannTheta m.periodMatrix ((D q).L z - e) = 0 := by
  simp [zerosIn]

theorem analyticOrderAt_ne_top_zeros {e : κ → ℂ} (he : e ∈ m.goodSet p₀) (q : M) {a : ℂ}
    (ha : a ∈ Metric.ball (D q).c (2 * (D q).R)) :
    analyticOrderAt (fun z => riemannTheta m.periodMatrix ((D q).L z - e)) a ≠ ⊤ := by
  set i := atlasChartIdx S q
  have hat : a ∈ (S.chart i).target := (D q).ball_sub ha
  have hp : (S.chart i).symm a ∈ (S.chart i).source := (S.chart i).map_target hat
  have h := thetaPullbackOrderChain_eq_of_chart (m := m) (p₀ := p₀) e hp (D q).lift
    (by rw [(S.chart i).right_inv hat]; exact ha)
  rw [(S.chart i).right_inv hat] at h
  rw [← h]
  exact thetaPullbackOrderChain_ne_top e he _

include hZf in
/-- **The argument principle in one disc**:
`∫ ∂̄χ_q · L_{q,j} f′/f = −π Σ_{a ∈ Z_q(e)} ord_a(f) L_{q,j}(a)`. -/
theorem integral_localDbar_L_logDeriv (hD : ZeroDiscs.Disj D) {e : κ → ℂ}
    (he : e ∈ tubeSet D Zf) {q : M} (hq : q ∈ Zf) (j : κ) :
    ∫ z, localDbar (D q).test z * ((D q).L z j *
        deriv (fun w => riemannTheta m.periodMatrix ((D q).L w - e)) z /
          riemannTheta m.periodMatrix ((D q).L z - e)) =
      -(π : ℂ) * ∑ a ∈ zerosIn D he.1 q,
        (analyticOrderNatAt (fun w => riemannTheta m.periodMatrix ((D q).L w - e)) a : ℂ) *
          (D q).L a j := by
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
  have hh : AnalyticOnNhd ℂ (fun w => (D q).L w j) (D q).Ω₀ := fun z hz =>
    ((differentiableOn_pi.1 (D q).lift.differentiableOn j).analyticAt
      (Metric.isOpen_ball.mem_nhds hz))
  have h := integral_localDbar_mul_logDeriv (D q).test hPΩ hχ1 hf hh
    (fun z hz h0 => (mem_zerosIn D he.1 q).2 ⟨hz, h0⟩)
    (fun a ha => analyticOrderAt_ne_top_zeros D he.1 q (hPΩ a ha))
  simpa only [mul_div_assoc] using h

/-! ### The finite zero sum is a lift of `AJ(D_e)` -/

/-- `AJ(D_e) = Σ_{p ∈ Z(e)} ord_p · AJ(p)`. -/
theorem ajSum_zeroDivisor_eq_sum (e : κ → ℂ) (he : e ∈ m.goodSet p₀) :
    m.ajSum p₀ (zeroDivisor e he) = ∑ p ∈ (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset,
      (m.thetaPullbackOrderChain p₀ e p).toNat • m.abelJacobi p₀ p := by
  classical
  have h1 : m.ajSum p₀ (zeroDivisor e he) =
      ((Multiset.map (zeroDivisor e he) Finset.univ.val).map (m.abelJacobi p₀)).sum := by
    rw [Multiset.map_map]
    rfl
  rw [h1, map_zeroDivisor, zeroMultiset, ← Multiset.coe_mapAddMonoidHom, map_sum,
    Multiset.sum_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_nsmul, Multiset.sum_nsmul, Multiset.coe_mapAddMonoidHom, Multiset.map_singleton,
    Multiset.sum_singleton]

/-- The finite zero sum `Σ_q Σ_{a ∈ Z_q(e)} ord_a L_q(a)`. -/
def zeroSumFin {e : κ → ℂ} (he : e ∈ m.goodSet p₀) : κ → ℂ :=
  ∑ q ∈ Zf, ∑ a ∈ zerosIn D he q,
    (analyticOrderNatAt (fun w => riemannTheta m.periodMatrix ((D q).L w - e)) a : ℂ) • (D q).L a

include hZf in
/-- **The finite zero sum is a lift of `AJ(D_e)`.** -/
theorem mk_zeroSumFin (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) :
    Jac.mk _ (zeroSumFin D Zf he.1) = m.ajSum p₀ (zeroDivisor e he.1) := by
  classical
  set φs : M → ℂ → M := fun q => (S.chart (atlasChartIdx S q)).symm
  set img : M → Finset M := fun q => (zerosIn D he.1 q).image (φs q)
  -- orders agree
  have hord : ∀ q, ∀ a ∈ zerosIn D he.1 q,
      analyticOrderNatAt (fun w => riemannTheta m.periodMatrix ((D q).L w - e)) a =
        (m.thetaPullbackOrderChain p₀ e (φs q a)).toNat := by
    intro q a ha
    have haB := ((mem_zerosIn D he.1 q).1 ha).1
    have hat : a ∈ (S.chart (atlasChartIdx S q)).target := (D q).ball_sub haB
    have hp := (S.chart (atlasChartIdx S q)).map_target hat
    have h := thetaPullbackOrderChain_eq_of_chart (m := m) (p₀ := p₀) e hp (D q).lift
      (by rw [(S.chart _).right_inv hat]; exact haB)
    rw [(S.chart _).right_inv hat] at h
    simp only [φs, h, analyticOrderNatAt]
  -- each disc
  have hdisc : ∀ q ∈ Zf, Jac.mk m.periodMatrix (∑ a ∈ zerosIn D he.1 q,
      (analyticOrderNatAt (fun w => riemannTheta m.periodMatrix ((D q).L w - e)) a : ℂ) •
        (D q).L a) = ∑ p ∈ img q, (m.thetaPullbackOrderChain p₀ e p).toNat • m.abelJacobi p₀ p := by
    intro q _
    rw [Finset.sum_image]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, hord q a ha,
        (D q).lift.mk_eq ((mem_zerosIn D he.1 q).1 ha).1]
    · intro a ha b hb hab
      have ha' := (D q).ball_sub ((mem_zerosIn D he.1 q).1 ha).1
      have hb' := (D q).ball_sub ((mem_zerosIn D he.1 q).1 hb).1
      have := congrArg (S.chart (atlasChartIdx S q)) hab
      simp only [φs] at this
      rwa [(S.chart _).right_inv ha', (S.chart _).right_inv hb'] at this
  -- disjointness of the images
  have hdisj : (Zf : Set M).PairwiseDisjoint img := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp1
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hp2
    exact (hD q₁ ((hZf q₁).1 hq₁) q₂ ((hZf q₂).1 hq₂) hne).ne_of_mem
      ⟨a, ((mem_zerosIn D he.1 q₁).1 ha).1, rfl⟩ ⟨b, ((mem_zerosIn D he.1 q₂).1 hb).1, hba⟩ rfl
  -- the union is the zero set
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
  rw [ajSum_zeroDivisor_eq_sum, ← hunion, Finset.sum_biUnion hdisj, zeroSumFin, map_sum]
  exact Finset.sum_congr rfl hdisc

/-! ### The integral form of the zero sum -/

theorem clm_apply_eq_sum_single (A : (κ → ℂ) →L[ℂ] ℂ) (w : κ → ℂ) :
    A w = ∑ l, w l * A (Pi.single l 1) := by
  conv_lhs => rw [show w = ∑ l, w l • (Pi.single l 1 : κ → ℂ) by
    funext k; simp [Pi.single_apply]]
  rw [map_sum]
  simp [map_smul]

namespace ZeroDisc

variable {q : M} (Dq : m.ZeroDisc p₀ e₀ q)

theorem continuous_localDbar_test : Continuous (localDbar Dq.test) :=
  (ArithCoh.Archimedean.chartDbar Dq.Ω₀ Dq.test).contDiff.continuous

theorem hasCompactSupport_localDbar_test : HasCompactSupport (localDbar Dq.test) :=
  (ArithCoh.Archimedean.chartDbar Dq.Ω₀ Dq.test).hasCompactSupport

/-- The weight `g_{jl} = ∂̄χ · L_j ω_l`. -/
def gW (j l : κ) (z : ℂ) : ℂ :=
  localDbar Dq.test z * (Dq.L z j * (m.normalizedBasis l).1 (atlasChartIdx S q) z)

theorem tsupport_gW (j l : κ) : tsupport (Dq.gW j l) ⊆ tsupport (localDbar Dq.test) :=
  tsupport_mul_subset_left

theorem continuousAt_L {z : ℂ} (hz : z ∈ Metric.ball Dq.c (2 * Dq.R)) : ContinuousAt Dq.L z :=
  (Dq.lift.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).continuousAt

theorem continuous_gW (j l : κ) : Continuous (Dq.gW j l) := by
  have := continuous_smul_of_continuousAt_tsupport Dq.continuous_localDbar_test
    (φ := fun z => Dq.L z j * (m.normalizedBasis l).1 (atlasChartIdx S q) z) fun z hz => by
      have hzB := Dq.tsupport_localDbar_test_sub_ball hz
      exact ((continuous_apply j).continuousAt.comp (Dq.continuousAt_L hzB)).mul
        ((Dq.holo_on_ball l).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hzB))
  simpa [smul_eq_mul] using this

theorem hasCompactSupport_gW (j l : κ) : HasCompactSupport (Dq.gW j l) :=
  Dq.hasCompactSupport_localDbar_test.mul_right

end ZeroDisc

variable {D Zf}

include hZf in
theorem theta_ne_zero_of_mem_tsupport (hD : ZeroDiscs.Disj D) {e : κ → ℂ}
    (he : e ∈ tubeSet D Zf) {q : M} (hq : q ∈ Zf) {z : ℂ}
    (hz : z ∈ tsupport (localDbar (D q).test)) :
    riemannTheta m.periodMatrix ((D q).L z - e) ≠ 0 := fun h0 =>
  ((D q).tsupport_localDbar_test hz).2
    (mem_ball_half_of_theta_eq_zero D Zf hZf hD he.2 hq ((D q).tsupport_localDbar_test_sub_ball hz) h0)

variable (D Zf)

/-- **The integral form of the zero sum**
`T_j(e) = −π⁻¹ Σ_q Σ_l ∫ ∂̄χ_q L_{q,j} ω_l · ∂_l log θ(L_q − e)`. -/
def zeroSumT (e : κ → ℂ) (j : κ) : ℂ :=
  -(π : ℂ)⁻¹ * ∑ q ∈ Zf, ∑ l, ∫ z, (D q).gW j l z *
    thetaLogDeriv m.periodMatrix ((D q).L z - e) (Pi.single l 1)

include hZf in
theorem integrable_gW_mul (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) {q : M}
    (hq : q ∈ Zf) (j l : κ) :
    Integrable fun z => (D q).gW j l z *
      thetaLogDeriv m.periodMatrix ((D q).L z - e) (Pi.single l 1) := by
  have hc := continuous_smul_of_continuousAt_tsupport ((D q).continuous_gW j l)
    (φ := fun z => thetaLogDeriv m.periodMatrix ((D q).L z - e) (Pi.single l 1)) fun z hz => by
      have hz' := (D q).tsupport_gW j l hz
      have hzB := (D q).tsupport_localDbar_test_sub_ball hz'
      have hθ := theta_ne_zero_of_mem_tsupport hZf hD he hq hz'
      have hcont : ContinuousAt (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1))
          ((D q).L z - e) :=
        ((contDiffOn_thetaLogDeriv m.isSiegel.2 (Pi.single l 1)).continuousOn.continuousAt
          ((isOpen_ne_fun (riemannTheta_continuous m.isSiegel.2) continuous_const).mem_nhds hθ))
      exact hcont.comp (f := fun z => (D q).L z - e) (((D q).continuousAt_L hzB).sub
        continuousAt_const)
  simp only [smul_eq_mul] at hc
  exact hc.integrable_of_hasCompactSupport ((D q).hasCompactSupport_gW j l).mul_right

include hZf in
/-- **`T(e)` is the finite zero sum** (argument principle), hence a lift of `AJ(D_e)`. -/
theorem zeroSumT_eq (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) :
    zeroSumT D Zf e = zeroSumFin D Zf he.1 := by
  funext j
  have hdisc : ∀ q ∈ Zf, ∑ l, ∫ z, (D q).gW j l z *
      thetaLogDeriv m.periodMatrix ((D q).L z - e) (Pi.single l 1) =
      -(π : ℂ) * ∑ a ∈ zerosIn D he.1 q,
        (analyticOrderNatAt (fun w => riemannTheta m.periodMatrix ((D q).L w - e)) a : ℂ) *
          (D q).L a j := by
    intro q hq
    rw [← integral_finset_sum _ fun l _ => integrable_gW_mul D Zf hZf hD he hq j l,
      ← integral_localDbar_L_logDeriv D Zf hZf hD he hq j]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    by_cases h0 : localDbar (D q).test z = 0
    · simp [ZeroDisc.gW, h0]
    have hzB := ((D q).mem_of_localDbar_test_ne h0).1
    rw [((D q).lift.hasDerivAt_theta (D q).deriv e hzB).deriv,
      clm_apply_eq_sum_single, mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ZeroDisc.gW, thetaLogDeriv]
    ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [zeroSumT, Finset.sum_congr rfl hdisc, zeroSumFin, Finset.sum_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  field_simp

include hZf in
theorem mk_zeroSumT (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) :
    Jac.mk _ (zeroSumT D Zf e) = m.ajSum p₀ (zeroDivisor e he.1) := by
  rw [zeroSumT_eq D Zf hZf hD he, mk_zeroSumFin D Zf hZf hD he]

include hZf in
/-- **Differentiation under the integral**, one disc. -/
theorem hasFDerivAt_integral_gW (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf)
    {q : M} (hq : q ∈ Zf) (j l : κ) :
    HasFDerivAt (fun e => ∫ z, (D q).gW j l z *
        thetaLogDeriv m.periodMatrix ((D q).L z - e) (Pi.single l 1))
      (∫ z, -((D q).gW j l z • fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1))
        ((D q).L z - e))) e :=
  hasFDerivAt_integral_mul_comp_sub ((D q).continuous_gW j l) ((D q).hasCompactSupport_gW j l)
    Metric.isOpen_ball (((D q).tsupport_gW j l).trans (D q).tsupport_localDbar_test_sub_ball)
    (D q).lift.differentiableOn.continuousOn
    (isOpen_ne_fun (riemannTheta_continuous m.isSiegel.2) continuous_const)
    ((contDiffOn_thetaLogDeriv m.isSiegel.2 (Pi.single l 1)).of_le (by simp))
    fun z hz => theta_ne_zero_of_mem_tsupport hZf hD he hq ((D q).tsupport_gW j l hz)

include hZf in
theorem hasFDerivAt_zeroSumT_apply (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf)
    (j : κ) :
    HasFDerivAt (fun e => zeroSumT D Zf e j)
      (-(π : ℂ)⁻¹ • ∑ q ∈ Zf, ∑ l, ∫ z, -((D q).gW j l z •
        fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1)) ((D q).L z - e))) e := by
  unfold zeroSumT
  refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun q hq => HasFDerivAt.fun_sum fun l _ =>
    hasFDerivAt_integral_gW D Zf hZf hD he hq j l) _ |>.congr_fderiv ?_
  rfl

include hZf in
theorem differentiableAt_zeroSumT (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) :
    DifferentiableAt ℂ (zeroSumT D Zf) e :=
  differentiableAt_pi.2 fun j => (hasFDerivAt_zeroSumT_apply D Zf hZf hD he j).differentiableAt

/-! ### The derivative at the centre -/

theorem theta_mem_nhds_ne {x : κ → ℂ} (hx : riemannTheta m.periodMatrix x ≠ 0) :
    {y | riemannTheta m.periodMatrix y ≠ 0} ∈ 𝓝 x :=
  (isOpen_ne_fun (riemannTheta_continuous m.isSiegel.2) continuous_const).mem_nhds hx

theorem differentiableAt_thetaLogDeriv {x : κ → ℂ} (hx : riemannTheta m.periodMatrix x ≠ 0)
    (u : κ → ℂ) : DifferentiableAt ℂ (fun y => thetaLogDeriv m.periodMatrix y u) x :=
  ((contDiffOn_thetaLogDeriv m.isSiegel.2 u).differentiableOn (by simp)).differentiableAt
    (theta_mem_nhds_ne hx)

theorem continuousAt_fderiv_thetaLogDeriv {x : κ → ℂ} (hx : riemannTheta m.periodMatrix x ≠ 0)
    (u : κ → ℂ) :
    ContinuousAt (fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y u)) x :=
  ((contDiffOn_thetaLogDeriv m.isSiegel.2 u).continuousOn_fderiv_of_isOpen
    (isOpen_ne_fun (riemannTheta_continuous m.isSiegel.2) continuous_const) (by simp)).continuousAt
    (theta_mem_nhds_ne hx)


namespace ZeroDisc

variable {q : M} (Dq : m.ZeroDisc p₀ e₀ q)

theorem ne_center_of_mem_tsupport {z : ℂ} (hz : z ∈ tsupport (localDbar Dq.test)) : z ≠ Dq.c :=
  fun h => (Dq.tsupport_localDbar_test hz).2 (h ▸ Metric.mem_ball_self (half_pos Dq.R_pos))

theorem theta_ne_zero_punctured {z : ℂ} (hz : z ∈ Metric.ball Dq.c (2 * Dq.R)) (hzc : z ≠ Dq.c) :
    riemannTheta m.periodMatrix (Dq.L z - e₀) ≠ 0 := Dq.isolated z hz hzc

/-- `H_v(z) = ∂_v log θ(L(z) − e₀)`. -/
def Hv (v : κ → ℂ) (z : ℂ) : ℂ := thetaLogDeriv m.periodMatrix (Dq.L z - e₀) v

theorem hasDerivAt_Hv (v : κ → ℂ) {z : ℂ} (hz : z ∈ Metric.ball Dq.c (2 * Dq.R))
    (hzc : z ≠ Dq.c) :
    HasDerivAt (Dq.Hv v) (fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y v) (Dq.L z - e₀)
      (fun l => (m.normalizedBasis l).1 (atlasChartIdx S q) z)) z :=
  (differentiableAt_thetaLogDeriv (Dq.theta_ne_zero_punctured hz hzc) v).hasFDerivAt.comp_hasDerivAt
    (f := fun x => Dq.L x - e₀) z ((Dq.deriv z hz).sub_const e₀)

theorem analyticAt_F (j : κ) (v : κ → ℂ) {z : ℂ} (hz : z ∈ Metric.ball Dq.c (2 * Dq.R))
    (hzc : z ≠ Dq.c) : AnalyticAt ℂ (fun w => Dq.L w j * Dq.Hv v w) z := by
  have hU : IsOpen (Metric.ball Dq.c (2 * Dq.R) \ {Dq.c}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  refine DifferentiableOn.analyticAt (s := Metric.ball Dq.c (2 * Dq.R) \ {Dq.c}) ?_
    (hU.mem_nhds ⟨hz, hzc⟩)
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  have hwB := hw.1
  exact ((differentiableOn_pi.1 Dq.lift.differentiableOn j).differentiableAt
    (Metric.isOpen_ball.mem_nhds hwB)).mul (Dq.hasDerivAt_Hv v hwB hw.2).differentiableAt

theorem integrable_gW_fderiv (j l : κ) :
    Integrable fun z => -(Dq.gW j l z •
      fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1)) (Dq.L z - e₀)) := by
  have hc := continuous_smul_of_continuousAt_tsupport (E := (κ → ℂ) →L[ℂ] ℂ) (Dq.continuous_gW j l)
    (φ := fun z => fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1))
      (Dq.L z - e₀)) fun z hz => by
      have hz' := Dq.tsupport_gW j l hz
      have hzB := Dq.tsupport_localDbar_test_sub_ball hz'
      exact (continuousAt_fderiv_thetaLogDeriv (Dq.theta_ne_zero_punctured hzB
        (Dq.ne_center_of_mem_tsupport hz')) _).comp (f := fun z => Dq.L z - e₀)
        ((Dq.continuousAt_L hzB).sub continuousAt_const)
  exact hc.neg.integrable_of_hasCompactSupport (Dq.hasCompactSupport_gW j l).smul_right.neg

/-- **The derivative identity in one disc**:
`Σ_l ∫ g_{jl} · ∂_v ∂_l log θ(L − e₀) = −Σ_k v_k ∫ ∂̄χ ω_j ∂_k log θ(L − e₀)`. -/
theorem sum_integral_gW_fderiv (j : κ) (v : κ → ℂ) :
    ∑ l, ∫ z, Dq.gW j l z *
        fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1)) (Dq.L z - e₀) v =
      -∑ k, v k * ∫ z, localDbar Dq.test z * Dq.logDerivMix k j z := by
  set χ := Dq.test
  set i := atlasChartIdx S q
  have hint : ∀ l, Integrable fun z => Dq.gW j l z *
      fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1)) (Dq.L z - e₀) v := by
    intro l
    have h1 := ((Dq.integrable_gW_fderiv j l).apply_continuousLinearMap v).neg
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp
  rw [← integral_finset_sum _ fun l _ => hint l]
  -- (b) pointwise: `Σ_l g_l ∂_v ∂_l log θ = ∂̄χ L_j H_v′`
  have hpt1 : (fun z => ∑ l, Dq.gW j l z *
      fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1)) (Dq.L z - e₀) v) =
      fun z => localDbar χ z * (Dq.L z j * _root_.deriv (Dq.Hv v) z) := by
    funext z
    by_cases h0 : localDbar χ z = 0
    · simp [gW, χ, h0]
    obtain ⟨hzB, hzc⟩ := Dq.mem_of_localDbar_test_ne h0
    rw [(Dq.hasDerivAt_Hv v hzB hzc).deriv, clm_apply_eq_sum_single, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fderiv_thetaLogDeriv_symm m.isSiegel.2 (Dq.theta_ne_zero_punctured hzB hzc)]
    simp only [gW, χ]
    ring
  rw [hpt1]
  -- (d) integration by parts
  have hF : ∀ z ∈ tsupport χ, (∀ᶠ w in 𝓝 z, χ w = 1) ∨
      AnalyticAt ℂ (fun w => Dq.L w j * Dq.Hv v w) z := by
    intro z hz
    by_cases hzc : z = Dq.c
    · exact Or.inl (hzc ▸ Dq.test_eventually_one)
    · exact Or.inr (Dq.analyticAt_F j v (Dq.tsupport_test_sub_ball hz) hzc)
  have hibp := integral_localDbar_mul_deriv_eq_zero χ hF
  have hpt2 : (fun z => localDbar χ z * (Dq.L z j * _root_.deriv (Dq.Hv v) z)) = fun z =>
      localDbar χ z * _root_.deriv (fun w => Dq.L w j * Dq.Hv v w) z -
        localDbar χ z * ((m.normalizedBasis j).1 i z * Dq.Hv v z) := by
    funext z
    by_cases h0 : localDbar χ z = 0
    · simp [h0]
    obtain ⟨hzB, hzc⟩ := Dq.mem_of_localDbar_test_ne h0
    have hLj : HasDerivAt (fun w => Dq.L w j) ((m.normalizedBasis j).1 i z) z :=
      hasDerivAt_pi.1 (Dq.deriv z hzB) j
    have hm : HasDerivAt (fun w => Dq.L w j * Dq.Hv v w) _ z :=
      hLj.mul (Dq.hasDerivAt_Hv v hzB hzc).differentiableAt.hasDerivAt
    rw [hm.deriv]
    ring
  have hi1 : Integrable fun z => localDbar χ z * _root_.deriv (fun w => Dq.L w j * Dq.Hv v w) z :=
    integrable_localDbar_mul_off χ Dq.test_eventually_one fun z hz hzc =>
      (Dq.analyticAt_F j v hz hzc).deriv.continuousAt
  have hcontH : ∀ z ∈ (Dq.Ω₀ : Set ℂ), z ≠ Dq.c → ContinuousAt (Dq.Hv v) z := fun z hz hzc =>
    (Dq.hasDerivAt_Hv v hz hzc).continuousAt
  have hi2 : Integrable fun z => localDbar χ z * ((m.normalizedBasis j).1 i z * Dq.Hv v z) :=
    integrable_localDbar_mul_off χ Dq.test_eventually_one fun z hz hzc =>
      ((Dq.holo_on_ball j).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)).mul
        (hcontH z hz hzc)
  rw [hpt2, integral_sub hi1 hi2, hibp, zero_sub, neg_inj]
  -- (e) expand `H_v` in the basis
  have hpt3 : (fun z => localDbar χ z * ((m.normalizedBasis j).1 i z * Dq.Hv v z)) =
      fun z => ∑ k, v k * (localDbar χ z * Dq.logDerivMix k j z) := by
    funext z
    simp only [Hv, logDerivMix, thetaLogDeriv, i]
    rw [clm_apply_eq_sum_single (fderiv ℂ (riemannTheta m.periodMatrix) (Dq.L z - e₀)) v,
      Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hik : ∀ k, Integrable fun z => v k * (localDbar χ z * Dq.logDerivMix k j z) := fun k =>
    (integrable_localDbar_mul_off χ Dq.test_eventually_one fun z hz hzc =>
      Dq.continuousAt_logDerivMix hz hzc k j).const_mul _
  rw [hpt3, integral_finset_sum _ fun k _ => hik k]
  simp only [integral_const_mul]

end ZeroDisc

theorem mem_tubeSet_self (hZf' : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e₀) (he₀ : e₀ ∈ m.goodSet p₀) :
    e₀ ∈ tubeSet D Zf :=
  ⟨he₀, fun p hp => ⟨p, (hZf' p).2 hp, (D p).mem_inner_self⟩⟩

include hZf in
/-- **`DT(e₀) = id`.** -/
theorem hasFDerivAt_zeroSumT (hD : ZeroDiscs.Disj D) (he₀ : e₀ ∈ m.goodSet p₀) :
    HasFDerivAt (zeroSumT D Zf) (ContinuousLinearMap.id ℂ (κ → ℂ)) e₀ := by
  have he := mem_tubeSet_self D Zf hZf he₀
  refine hasFDerivAt_pi'' fun j => ?_
  convert hasFDerivAt_zeroSumT_apply D Zf hZf hD he j using 1
  ext v
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_id', Function.comp_apply,
    id_eq, ContinuousLinearMap.proj_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_sum', Finset.sum_apply]
  have happ : ∀ q l, (∫ z, -((D q).gW j l z • fderiv ℂ
      (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1)) ((D q).L z - e₀))) v =
      -∫ z, (D q).gW j l z *
        fderiv ℂ (fun y => thetaLogDeriv m.periodMatrix y (Pi.single l 1)) ((D q).L z - e₀) v := by
    intro q l
    rw [ContinuousLinearMap.integral_apply ((D q).integrable_gW_fderiv j l), ← integral_neg]
    rfl
  simp only [happ, Finset.sum_neg_distrib, (D _).sum_integral_gW_fderiv j v, neg_neg]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_integral_localDbar_logDeriv_mix D Zf hZf hD]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  field_simp

/-! ### Assembly: `AJ(D_e) = [e] − κ₀` and Jacobi inversion -/

variable {D Zf}

/-- **The local zero-sum lift exists at every point of the good set.** -/
theorem hasZeroSumLift (he₀ : e₀ ∈ m.goodSet p₀) : m.HasZeroSumLift p₀ e₀ := by
  obtain ⟨D, hD⟩ := exists_zeroDiscs (m := m) (p₀ := p₀) e₀ he₀
  set Zf := (finite_thetaZeros (m := m) (p₀ := p₀) e₀ he₀).toFinset
  have hZf : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e₀ := fun p => Set.Finite.mem_toFinset _
  exact ⟨tubeSet D Zf, tubeSet_mem_nhds D Zf hZf he₀, zeroSumT D Zf,
    fun e he => ⟨he.1, mk_zeroSumT D Zf hZf hD he⟩,
    fun e he => differentiableAt_zeroSumT D Zf hZf hD he, hasFDerivAt_zeroSumT D Zf hZf hD he₀⟩

variable (m p₀) in
/-- **`AJ(D_e) = [e] − κ₀`** for a constant `κ₀` and every `e` in the good set (plan step R7). -/
theorem exists_ajSum_zeroDivisor_eq_mk_sub :
    ∃ κ₀ : Jac m.periodMatrix, ∀ (e : κ → ℂ) (he : e ∈ m.goodSet p₀),
      m.ajSum p₀ (zeroDivisor e he) = Jac.mk _ e - κ₀ :=
  exists_ajSum_zeroDivisor_eq fun _ he => hasZeroSumLift he

variable (m p₀) in
/-- The constant `κ₀` of `AJ(D_e) = [e] − κ₀`. -/
def riemannConst₀ : Jac m.periodMatrix := (exists_ajSum_zeroDivisor_eq_mk_sub m p₀).choose

/-- **Sum of the zeros**: `AJ(D_e) = [e] − κ₀` on the good set. -/
theorem ajSum_zeroDivisor (e : κ → ℂ) (he : e ∈ m.goodSet p₀) :
    m.ajSum p₀ (zeroDivisor e he) = Jac.mk _ e - m.riemannConst₀ p₀ :=
  (exists_ajSum_zeroDivisor_eq_mk_sub m p₀).choose_spec e he

variable (m p₀) in
/-- **Jacobi inversion** (plan step R8, the field `jacobi_inversion` of `RiemannClassical`). -/
theorem jacobi_inversion : ∀ x : Jac m.periodMatrix, ∃ P : Fin (genus S) → M, m.ajSum p₀ P = x :=
  jacobi_inversion_of_ajSum_zeroDivisor ajSum_zeroDivisor

end NondegChainMarking

end ArithCoh.Theta
