module

public import RequestProject.Theta.Support.RiemannReduced
public import RequestProject.Theta.Support.RiemannThetaSubW

/-!
# Riemann's theorem, layer R10: `W_{g−1} + κ₀ ⊆ Θ`

Plan step R10 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`).

Near a reduced `e₁` (`exists_reduced`) each of the `g` discs carries one simple zero `a_q(e)`, holomorphic
in `e`, and `Ψ(a(e)) = e + C` with `Ψ(z) = Σ_q L_q(z_q)`. So `DΨ` is invertible at `a(e₁)`; by the inverse
function theorem every `z` near `a(e₁)` is `a(e)` for some `e` (**`exists_realization`**). For such `z`,
`f_e(φ_{q₀}⁻¹ z_{q₀}) = 0` and `[e] = Σ_q AJ(φ_q⁻¹ z_q) + κ₀` give `Σ_{q ≠ q₀} AJ(φ_q⁻¹ z_q) + κ₀ ∈ Θ`
on a box of `M^{g−1}`; the identity theorem on `M^{g−1}` (`forall_sgnSum_mem_of_box`) spreads this to all
of `M^{g−1}` (**`W_subset_theta`**).
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M} {e₀ : κ → ℂ}

variable (D : ∀ q : M, m.ZeroDisc p₀ e₀ q) (Zf : Finset M)
variable (hZf : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e₀)

include hZf in
/-- A disc carrying one simple zero. -/
theorem zerosIn_eq_singleton (hD : ZeroDiscs.Disj D) {e : κ → ℂ} (he : e ∈ tubeSet D Zf) {q : M}
    (hq : q ∈ Zf) (hc : cntIn D he.1 q = 1) :
    zerosIn D he.1 q = {locSum D q id e / -(π : ℂ)} ∧ ∀ w : ℂ → ℂ,
      AnalyticOnNhd ℂ w (Metric.ball (D q).c (2 * (D q).R)) →
        locSum D q w e = -(π : ℂ) * w (locSum D q id e / -(π : ℂ)) := by
  have hpos := fun a (ha : a ∈ zerosIn D he.1 q) => analyticOrderNatAt_pos_of_mem_zerosIn D he.1 ha
  have hcard : (zerosIn D he.1 q).card = 1 := by
    have hle : (zerosIn D he.1 q).card ≤ 1 := by
      rw [← hc, cntIn, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun a ha => hpos a ha
    have hne : (zerosIn D he.1 q).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [cntIn, h0, Finset.sum_empty] at hc
      exact zero_ne_one hc
    have := hne.card_pos
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
  have hord : analyticOrderNatAt (fun z => riemannTheta m.periodMatrix ((D q).L z - e)) a = 1 := by
    rw [← hc, cntIn, ha, Finset.sum_singleton]
  have hloc : ∀ w : ℂ → ℂ, AnalyticOnNhd ℂ w (Metric.ball (D q).c (2 * (D q).R)) →
      locSum D q w e = -(π : ℂ) * w a := by
    intro w hw
    rw [locSum_eq D Zf hZf hD he hq hw, ha, Finset.sum_singleton, hord]
    simp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hA : locSum D q id e / -(π : ℂ) = a := by
    rw [hloc id analyticOnNhd_id]
    field_simp
    simp
  rw [hA]
  exact ⟨ha, hloc⟩

variable (m p₀) in
/-- **A box of `g` open sets realised by zero divisors**: for `P` in the box,
`AJ(P_{q₀}) − (Σ_q AJ(P_q) + κ₀) ∈ Θ` for every `q₀`. -/
theorem exists_box :
    ∃ (Zf : Finset M) (U : ↥Zf → Set M), Zf.card = genus S ∧ (∀ q, IsOpen (U q)) ∧
      (∀ q, (U q).Nonempty) ∧ ∀ P : ↥Zf → M, (∀ q, P q ∈ U q) → ∀ q₀,
        m.abelJacobi p₀ (P q₀) - (∑ q, m.abelJacobi p₀ (P q) + m.riemannConst₀ p₀) ∈
          thetaDivisor m.periodMatrix := by
  classical
  obtain ⟨e₁, he₁, hred⟩ := exists_reduced (m := m) (p₀ := p₀)
  obtain ⟨D, hD⟩ := exists_zeroDiscs (m := m) (p₀ := p₀) e₁ he₁
  set Zf := (finite_thetaZeros (m := m) (p₀ := p₀) e₁ he₁).toFinset
  have hZf : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e₁ := fun p => Set.Finite.mem_toFinset _
  have hD' : ZeroDiscs.Disj D := hD
  have he₁t := mem_tubeSet_self D Zf hZf he₁
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- the counts at `e₁` are `1`
  have hc₁ : ∀ q ∈ Zf, cntIn D he₁ q = 1 := by
    intro q hq
    have hzi : zerosIn D he₁ q = {(D q).c} := by
      ext a
      constructor
      · intro ha
        obtain ⟨haB, h0⟩ := (mem_zerosIn D he₁ q).1 ha
        by_contra hac
        exact (D q).isolated a haB (by simpa using hac) h0
      · intro ha
        rw [Finset.mem_singleton] at ha
        subst ha
        exact center_mem_zerosIn D Zf hZf hq he₁
    have hcB : (D q).c ∈ Metric.ball (D q).c (2 * (D q).R) :=
      Metric.mem_ball_self (by linarith [(D q).R_pos])
    have h := thetaPullbackOrderChain_eq (m := m) (p₀ := p₀) e₁ q (D q).lift hcB
    have h1 := hred q ((hZf q).1 hq)
    rw [h] at h1
    rw [cntIn, hzi, Finset.sum_singleton, analyticOrderNatAt, h1]
    rfl
  have hcard : Zf.card = genus S := by
    rw [← sum_toNat_order_eq_genus e₁ he₁, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hred p ((hZf p).1 hp)]
    rfl
  have hev : ∀ᶠ e in 𝓝 e₁, ∀ q ∈ Zf, e ∈ tubeSet D Zf ∧
      ∀ he : e ∈ m.goodSet p₀, cntIn D he q = cntIn D he₁ q :=
    (eventually_all_finset Zf).2 fun q hq => eventually_cntIn_eq D Zf hZf hD' he₁ hq
  set A : (κ → ℂ) → (↥Zf → ℂ) := fun e q => locSum D q.1 id e / -(π : ℂ)
  set Ψ : (↥Zf → ℂ) → (κ → ℂ) := fun z => ∑ q : ↥Zf, (D q.1).L (z q)
  -- (i) one simple zero per disc, and `T = Ψ ∘ A`
  have hgood : ∀ᶠ e in 𝓝 e₁, ∃ he : e ∈ tubeSet D Zf,
      (∀ q : ↥Zf, A e q ∈ zerosIn D he.1 q.1) ∧ zeroSumT D Zf e = Ψ (A e) := by
    filter_upwards [hev, tubeSet_mem_nhds D Zf hZf he₁] with e hce he
    have hc : ∀ q ∈ Zf, cntIn D he.1 q = 1 := fun q hq =>
      ((hce q hq).2 he.1).trans (hc₁ q hq)
    have hs := fun q (hq : q ∈ Zf) => zerosIn_eq_singleton D Zf hZf hD' he hq (hc q hq)
    refine ⟨he, fun q => ?_, ?_⟩
    · rw [(hs q.1 q.2).1]
      exact Finset.mem_singleton_self _
    · funext j
      have hL : ∀ q, AnalyticOnNhd ℂ (fun z => (D q).L z j)
          (Metric.ball (D q).c (2 * (D q).R)) := fun q z hz =>
        ((differentiableOn_pi.1 (D q).lift.differentiableOn j).analyticAt
          (Metric.isOpen_ball.mem_nhds hz))
      have h1 : zeroSumT D Zf e j =
          -(π : ℂ)⁻¹ * ∑ q ∈ Zf, locSum D q (fun z => (D q).L z j) e := rfl
      rw [h1, Finset.sum_congr rfl fun q hq => (hs q hq).2 _ (hL q)]
      simp only [Ψ, A, Finset.sum_apply]
      rw [Finset.mul_sum, ← Finset.sum_coe_sort Zf]
      refine Finset.sum_congr rfl fun q _ => ?_
      field_simp
  -- (ii) `T − id` is constant near `e₁`
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (tubeSet_mem_nhds D Zf hZf he₁)
  have hderiv : ∀ e ∈ Metric.ball e₁ ρ,
      HasFDerivAt (zeroSumT D Zf) (ContinuousLinearMap.id ℂ (κ → ℂ)) e := fun e he =>
    HasZeroSumLift.hasFDerivAt_of_mem (N := tubeSet D Zf)
      (fun e he => ⟨he.1, mk_zeroSumT D Zf hZf hD' he⟩)
      (fun e he => differentiableAt_zeroSumT D Zf hZf hD' he)
      (mem_of_superset (Metric.isOpen_ball.mem_nhds he) hball) (hasZeroSumLift (hball he).1)
  have hconst : ∀ e ∈ Metric.ball e₁ ρ, zeroSumT D Zf e - e = zeroSumT D Zf e₁ - e₁ := by
    intro e he
    refine Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball e₁ ρ).isPreconnected
      (𝕜 := ℂ) (f := fun x => zeroSumT D Zf x - x) ?_ ?_ he (Metric.mem_ball_self hρ)
    · intro x hx
      exact ((hderiv x hx).differentiableAt.sub differentiableAt_id).differentiableWithinAt
    · intro x hx
      have := (hderiv x hx).sub (hasFDerivAt_id x)
      rw [sub_self] at this
      exact this.fderiv
  set C := zeroSumT D Zf e₁ - e₁
  have hΨA : ∀ᶠ e in 𝓝 e₁, Ψ (A e) = e + C := by
    filter_upwards [hgood, Metric.ball_mem_nhds e₁ hρ] with e hg hb
    obtain ⟨he, -, hT⟩ := hg
    rw [← hT, ← hconst e hb]
    abel
  -- (iii) derivatives and the inverse function theorem
  set zc := A e₁
  have hzc : ∀ q : ↥Zf, zc q ∈ Metric.ball (D q.1).c (2 * (D q.1).R) := by
    obtain ⟨he, hz, -⟩ := hgood.self_of_nhds
    exact fun q => ((mem_zerosIn D he.1 q.1).1 (hz q)).1
  have hAd : DifferentiableAt ℂ A e₁ := by
    refine differentiableAt_pi.2 fun q => ?_
    have h := (hasFDerivAt_locSum D Zf hZf hD' he₁t q.2 (w := id) continuousOn_id).const_mul
      (-(π : ℂ))⁻¹
    have hfun : (fun e => A e q) = fun e => (-(π : ℂ))⁻¹ * locSum D q.1 id e := by
      funext e; simp only [A, div_eq_inv_mul]
    rw [hfun]
    exact h
  set ωv : ↥Zf → κ → ℂ := fun q l => (m.normalizedBasis l).1 (atlasChartIdx S q.1) (zc q)
  set Ψ' : (↥Zf → ℂ) →L[ℂ] (κ → ℂ) := ∑ q : ↥Zf,
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (ωv q)).comp (ContinuousLinearMap.proj q)
  have hΨd : HasFDerivAt Ψ Ψ' zc := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) fun (q : ↥Zf) _ =>
      ((D q.1).deriv (zc q) (hzc q)).hasFDerivAt.comp zc (f := fun f : ↥Zf → ℂ => f q)
        (hasFDerivAt_apply q zc)
    simpa [Ψ', Ψ, Function.comp_def] using this
  have hΨc : ContDiffAt ℂ 1 Ψ zc := by
    refine ContDiffAt.sum fun q _ => ?_
    have hL : ContDiffAt ℂ 1 (D q.1).L (zc q) :=
      ((D q.1).lift.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hzc q))
    exact hL.comp zc (contDiff_apply ℂ ℂ q).contDiffAt
  have hcomp : Ψ'.comp (fderiv ℂ A e₁) = ContinuousLinearMap.id ℂ (κ → ℂ) := by
    have h1 : HasFDerivAt (Ψ ∘ A) (Ψ'.comp (fderiv ℂ A e₁)) e₁ := hΨd.comp e₁ hAd.hasFDerivAt
    have h2 : HasFDerivAt (Ψ ∘ A) (ContinuousLinearMap.id ℂ (κ → ℂ)) e₁ :=
      ((hasFDerivAt_id e₁).add_const C).congr_of_eventuallyEq (by
        filter_upwards [hΨA] with e he
        exact he)
    exact h1.unique h2
  have hsurj : Function.Surjective Ψ' := fun v =>
    ⟨fderiv ℂ A e₁ v, by
      have := congrArg (fun L : (κ → ℂ) →L[ℂ] (κ → ℂ) => L v) hcomp
      simpa using this⟩
  have hfin : Module.finrank ℂ (↥Zf → ℂ) = Module.finrank ℂ (κ → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hcard, m.card_eq_genus]
  have hinj : Function.Injective (Ψ' : (↥Zf → ℂ) →ₗ[ℂ] (κ → ℂ)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj
  set f' : (↥Zf → ℂ) ≃L[ℂ] (κ → ℂ) :=
    (LinearEquiv.ofBijective (Ψ' : (↥Zf → ℂ) →ₗ[ℂ] (κ → ℂ)) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hf' : HasFDerivAt Ψ (f' : (↥Zf → ℂ) →L[ℂ] (κ → ℂ)) zc := by
    convert hΨd using 1
  set H := hΨc.toOpenPartialHomeomorph Ψ hf' one_ne_zero
  have hzcH : zc ∈ H.source := hΨc.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  have hHΨ : ∀ z, H z = Ψ z := fun z => rfl
  -- (iv) realisation
  set G : Set (κ → ℂ) := {e | (∃ he : e ∈ tubeSet D Zf,
      (∀ q : ↥Zf, A e q ∈ zerosIn D he.1 q.1) ∧ zeroSumT D Zf e = Ψ (A e)) ∧
      Ψ (A e) = e + C ∧ A e ∈ H.source}
  have hG : G ∈ 𝓝 e₁ := hgood.and (hΨA.and (hAd.continuousAt.preimage_mem_nhds
    (H.open_source.mem_nhds hzcH)))
  have hΨzc : Ψ zc - C = e₁ := by
    have := hΨA.self_of_nhds
    rw [this]; abel
  have hcont : ContinuousAt (fun z => Ψ z - C) zc := hΨd.continuousAt.sub continuousAt_const
  have hreal : ∀ᶠ z in 𝓝 zc, z ∈ H.source ∧ Ψ z - C ∈ G :=
    Filter.Eventually.and (H.open_source.mem_nhds hzcH) (hcont.preimage_mem_nhds (by rw [hΨzc]; exact hG))
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1 hreal
  have hreal' : ∀ z ∈ Metric.ball zc δ, ∃ e : κ → ℂ, ∃ he : e ∈ tubeSet D Zf,
      (∀ q : ↥Zf, z q ∈ zerosIn D he.1 q.1) ∧
      Jac.mk _ e = ∑ q : ↥Zf, m.abelJacobi p₀ ((S.chart (atlasChartIdx S q.1)).symm (z q)) +
        m.riemannConst₀ p₀ := by
    intro z hz
    obtain ⟨hzH, ⟨he, hzeros, hT⟩, hΨ, hAH⟩ := hδball z hz
    have hAz : A (Ψ z - C) = z := H.injOn hAH hzH (by
      rw [hHΨ, hHΨ, hΨ]; abel)
    have hzq : ∀ q : ↥Zf, z q ∈ zerosIn D he.1 q.1 := fun q => by
      have := hzeros q; rwa [congrFun hAz q] at this
    refine ⟨Ψ z - C, he, hzq, ?_⟩
    have h1 := mk_zeroSumT D Zf hZf hD' he
    rw [ajSum_zeroDivisor, hT, hAz] at h1
    have h2 : Jac.mk _ (Ψ z) = ∑ q : ↥Zf,
        m.abelJacobi p₀ ((S.chart (atlasChartIdx S q.1)).symm (z q)) := by
      simp only [Ψ, map_sum]
      refine Finset.sum_congr rfl fun q _ => (D q.1).lift.mk_eq ?_
      exact ((mem_zerosIn D he.1 q.1).1 (hzq q)).1
    rw [← h2, h1]
    abel
  -- (v) the box
  have hsubB : ∀ q : ↥Zf, Metric.ball (zc q) δ ⊆ Metric.ball (D q.1).c (2 * (D q.1).R) := by
    intro q w hw
    have hu : Function.update zc q w ∈ Metric.ball zc δ := by
      rw [ball_pi zc hδ, Set.mem_univ_pi]
      intro q'
      by_cases hq : q' = q
      · subst hq; rw [Function.update_self]; exact hw
      · rw [Function.update_of_ne hq]; exact Metric.mem_ball_self hδ
    obtain ⟨e, he, hzeros, -⟩ := hreal' _ hu
    have := ((mem_zerosIn D he.1 q.1).1 (hzeros q)).1
    rwa [Function.update_self] at this
  have htar : ∀ q : ↥Zf, Metric.ball (zc q) δ ⊆ (S.chart (atlasChartIdx S q.1)).target :=
    fun q => (hsubB q).trans (D q.1).ball_sub
  refine ⟨Zf, fun q => (S.chart (atlasChartIdx S q.1)).symm '' Metric.ball (zc q) δ, hcard,
    fun q => (S.chart _).isOpen_image_symm_of_subset_target Metric.isOpen_ball (htar q),
    fun q => ⟨_, zc q, Metric.mem_ball_self hδ, rfl⟩, ?_⟩
  intro P hP q₀
  choose w hw hwP using hP
  have hz : w ∈ Metric.ball zc δ := by
    rw [ball_pi zc hδ, Set.mem_univ_pi]; exact hw
  obtain ⟨e, he, hzeros, hmk⟩ := hreal' w hz
  have hPw : ∀ q, (S.chart (atlasChartIdx S q.1)).symm (w q) = P q := hwP
  simp only [hPw] at hmk
  have h0 := ((mem_zerosIn D he.1 q₀.1).1 (hzeros q₀)).2
  rw [(D q₀.1).lift.theta_eq_zero_iff e ((mem_zerosIn D he.1 q₀.1).1 (hzeros q₀)).1, hPw,
    hmk] at h0
  exact h0

variable (m p₀) in
/-- **`W_{g−1} + κ₀ ⊆ Θ`** (plan step R10). -/
theorem W_subset_theta (hg : 0 < genus S) (P : Fin (genus S - 1) → M) :
    m.ajSum p₀ P + m.riemannConst₀ p₀ ∈ thetaDivisor m.periodMatrix := by
  classical
  obtain ⟨Zf, U, hcard, hUo, hUne, hbox⟩ := exists_box m p₀
  have hZne : Zf.Nonempty := Finset.card_pos.1 (hcard ▸ hg)
  obtain ⟨q₀, hq₀⟩ := hZne
  set q₀' : ↥Zf := ⟨q₀, hq₀⟩
  set ι := {q : ↥Zf // q ≠ q₀'}
  obtain ⟨p₁, hp₁⟩ := hUne q₀'
  -- the box condition on `M^ι`
  have hsplit : ∀ R : ↥Zf → M, ∑ q, m.abelJacobi p₀ (R q) =
      m.abelJacobi p₀ (R q₀') + ∑ i : ι, m.abelJacobi p₀ (R i.1) :=
    fun R => Fintype.sum_eq_add_sum_subtype_ne _ q₀'
  have hall := forall_sgnSum_mem_of_box (m := m) (p₀ := p₀) (fun _ : ι => true)
    (m.riemannConst₀ p₀) (U := fun i => U i.1) (fun i => hUo i.1) (fun i => hUne i.1) (by
      intro Q hQ
      set R : ↥Zf → M := fun q => if h : q = q₀' then p₁ else Q ⟨q, h⟩
      have hR : ∀ q, R q ∈ U q := by
        intro q
        by_cases h : q = q₀'
        · subst h; simp only [R, dif_pos rfl]; exact hp₁
        · simp only [R, dif_neg h]; exact hQ ⟨q, h⟩
      have h1 := hbox R hR q₀'
      rw [hsplit R] at h1
      have hRq : ∀ i : ι, R i.1 = Q i := fun i => by simp only [R, dif_neg i.2]; rfl
      simp only [hRq] at h1
      have h2 : m.abelJacobi p₀ (R q₀') - (m.abelJacobi p₀ (R q₀') +
          ∑ i : ι, m.abelJacobi p₀ (Q i) + m.riemannConst₀ p₀) =
          -(∑ i : ι, m.abelJacobi p₀ (Q i) + m.riemannConst₀ p₀) := by abel
      rw [h2, thetaDivisor_neg m.isSiegel.1] at h1
      simpa [sgnSum, sgnJ] using h1)
  -- transfer to `Fin (g − 1)`
  have hι : Fintype.card ι = genus S - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, Fintype.card_subtype_eq]
  set eqv := Fintype.equivFinOfCardEq hι
  have h := hall (fun i => P (eqv i))
  simp only [sgnSum, sgnJ, if_true] at h
  rwa [Equiv.sum_comp eqv (fun k => m.abelJacobi p₀ (P k))] at h

variable (m p₀) in
/-- **Riemann's theorem** `Θ = W_{g−1} + κ₀` (the field `riemann_theorem` of `RiemannClassical`, with
the explicit constant `κ₀ = riemannConst₀`). -/
theorem riemann_theorem_const (hg : 0 < genus S) (x : Jac m.periodMatrix) :
    x ∈ thetaDivisor m.periodMatrix ↔
      ∃ P : Fin (genus S - 1) → M, x = m.ajSum p₀ P + m.riemannConst₀ p₀ := by
  constructor
  · exact theta_subset_W m p₀ x
  · rintro ⟨P, rfl⟩
    exact W_subset_theta m p₀ hg P

end NondegChainMarking

end ArithCoh.Theta
