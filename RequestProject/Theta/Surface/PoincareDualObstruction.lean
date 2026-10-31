module

public import RequestProject.Theta.Surface.HodgeRank
public import RequestProject.Theta.Surface.ResearchProps
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# MT5D: why the Poincaré-dual input D4 is a genuine hypothesis on the marking

The marking axioms (α), (β), (γ) of `SymplecticMarking` only see **holomorphic** periods. A small
circle inside one chart disc is an embedded C¹ loop all of whose holomorphic periods vanish
(Cauchy). Appending such null loops to a marking (as extra `a`- *and* `b`-loops) keeps (α), (β),
(γ), but raises `card κ` arbitrarily. Hence:

* `circleLoop`, `chainIntegral_circleLoop`: a null embedded loop in every chart disc;
* `exists_nullLoop`: one exists on every nonempty surface;
* `SymplecticMarking.extendNull`: a marking extended by `n` copies of a null loop;
* `exists_marking_genus_lt_card`: **on every nonempty surface carrying one marking there is a
  marking with `genus S < card κ`**. So the MT5D target `card κ ≤ genus S` is *not* provable for
  arbitrary markings; it needs an extra hypothesis on the marking.
  `not_harmonicPeriodsExist_extendNull`, `not_genusEqMarkingCard_extendNull`: the same failure for
  `HarmonicPeriodsExist` and `GenusEqMarkingCard` of the extended markings.
* `not_deRhamPeriodsExist_extendNull`: the extended marking violates `DeRhamPeriodsExist`
  (D4's output), which is therefore exactly such a hypothesis: it is not implied by (α)–(γ).
  `DolbeaultReduction.lean` shows it is also necessary and, given the Hodge input, sufficient.
-/

@[expose] public noncomputable section

open Set Complex Real Metric
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

namespace ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### The circle `t ↦ c + r e^{2πit}` on `[0, 1]` -/

/-- The circle `t ↦ circleMap c r (2πt)`, run once on `[0, 1]`. -/
def circleCurve (c : ℂ) (r : ℝ) (t : ℝ) : ℂ := circleMap c r (2 * π * t)

theorem circleCurve_contDiff (c : ℂ) (r : ℝ) : ContDiff ℝ 1 (circleCurve c r) :=
  (contDiff_circleMap c r).comp (contDiff_const.mul contDiff_id)

theorem deriv_circleCurve (c : ℂ) (r t : ℝ) :
    deriv (circleCurve c r) t = (2 * π : ℝ) • (circleMap 0 r (2 * π * t) * I) := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((hasDerivAt_circleMap c r (2 * π * t)).scomp t h1).deriv

theorem circleCurve_one (c : ℂ) (r : ℝ) : circleCurve c r 1 = circleCurve c r 0 := by
  have := periodic_circleMap c r 0
  simp only [zero_add] at this
  simp [circleCurve, this]

theorem deriv_circleCurve_one (c : ℂ) (r : ℝ) :
    deriv (circleCurve c r) 1 = deriv (circleCurve c r) 0 := by
  have := periodic_circleMap 0 r 0
  simp only [zero_add] at this
  rw [deriv_circleCurve, deriv_circleCurve, mul_one, mul_zero, this]

theorem circleCurve_mem_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    circleCurve c r t ∈ closedBall c r :=
  circleMap_mem_closedBall c hr _

theorem circleCurve_injOn (c : ℂ) {r : ℝ} (hr : r ≠ 0) : (Ico (0 : ℝ) 1).InjOn (circleCurve c r) := by
  intro s hs t ht h
  have hinj := injOn_circleMap_of_abs_sub_le' (c := c) (a := 0) (b := 2 * π) hr (by simp)
  have hs' : 2 * π * s ∈ Ico (0 : ℝ) (2 * π) :=
    ⟨by nlinarith [pi_pos, hs.1], by nlinarith [pi_pos, hs.2]⟩
  have ht' : 2 * π * t ∈ Ico (0 : ℝ) (2 * π) :=
    ⟨by nlinarith [pi_pos, ht.1], by nlinarith [pi_pos, ht.2]⟩
  have := hinj hs' ht' h
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpi this

/-- The `[0, 1]`-parametrised circle integral is Mathlib's `∮`. -/
theorem integral_circleCurve (c : ℂ) (r : ℝ) (g : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..1, deriv (circleCurve c r) t • g (circleCurve c r t)) =
      ∮ z in C(c, r), g z := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  set F : ℝ → ℂ := fun θ => deriv (circleMap c r) θ • g (circleMap c r θ) with hF
  have hint : ∀ t, deriv (circleCurve c r) t • g (circleCurve c r t) = (2 * π : ℝ) • F (2 * π * t) := by
    intro t
    rw [deriv_circleCurve, hF]
    simp only [deriv_circleMap, circleCurve, smul_assoc]
  simp_rw [hint]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_left (fun x => F x) hpi,
    smul_smul, mul_inv_cancel₀ hpi, one_smul, mul_zero, mul_one]
  rfl

/-! ### A null embedded loop -/

variable (S) in
/-- A circle of radius `r > 0` around `c`, inside the target of chart `i`, as an embedded C¹ loop. -/
def circleLoop (i : S.ι) (c : ℂ) (r : ℝ) (hr : 0 < r) (hball : closedBall c r ⊆ (S.chart i).target) :
    EmbeddedLoop S where
  len := 0
  chain :=
    { index := fun _ => i
      curve := fun _ => circleCurve c r
      smooth := fun _ => circleCurve_contDiff c r
      mem := fun _ t _ => hball (circleCurve_mem_closedBall c hr.le t)
      join := fun k => k.elim0 }
  closed := by
    show (S.chart i).symm (circleCurve c r 1) = (S.chart i).symm (circleCurve c r 0)
    rw [circleCurve_one]
  regular := fun k t _ => by
    show deriv (circleCurve c r) t ≠ 0
    rw [deriv_circleCurve]
    refine smul_ne_zero (by positivity) (mul_ne_zero ?_ I_ne_zero)
    intro h
    exact hr.ne' (circleMap_eq_center_iff.1 h)
  velocity_join := fun k => k.elim0
  velocity_seam := by
    show deriv (transition S.chart i i) (circleCurve c r 1) * deriv (circleCurve c r) 1 =
      deriv (circleCurve c r) 0
    rw [transition_deriv_self S.chart i (hball (circleCurve_mem_closedBall c hr.le 1)), one_mul,
      deriv_circleCurve_one]
  injective := by
    intro k l s t hs ht h
    refine ⟨Fin.ext (by have := k.2; have := l.2; omega), ?_⟩
    have hsT : circleCurve c r s ∈ (S.chart i).symm.source :=
      hball (circleCurve_mem_closedBall c hr.le s)
    have htT : circleCurve c r t ∈ (S.chart i).symm.source :=
      hball (circleCurve_mem_closedBall c hr.le t)
    exact circleCurve_injOn c hr.ne' hs ht ((S.chart i).symm.injOn hsT htT h)

/-- Every holomorphic period of a chart circle vanishes (Cauchy). -/
theorem chainIntegral_circleLoop (i : S.ι) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hball : closedBall c r ⊆ (S.chart i).target) (f : holForms S) :
    chainIntegral S (circleLoop S i c r hr hball).toChartLoop f = 0 := by
  rw [chainIntegral_apply]
  change ∑ k : Fin 1, period (holFormToDifferential S f) i (circleCurve c r) = 0
  rw [Fin.sum_univ_one, period]
  simp only [coefficient_holFormToDifferential]
  rw [integral_circleCurve]
  have hd := f.2.1 i
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
    ((hd.mono hball).continuousOn) fun z hz => ?_
  exact hd.differentiableAt ((S.chart i).open_target.mem_nhds
    (hball (ball_subset_closedBall hz.1)))

/-- A null embedded loop: an embedded C¹ loop with all holomorphic periods zero. -/
def IsNullLoop (ℓ : EmbeddedLoop S) : Prop := ∀ f : holForms S, chainIntegral S ℓ.toChartLoop f = 0

variable (S) in
/-- Every nonempty surface carries a null embedded loop (a small circle in a chart disc). -/
theorem exists_nullLoop [Nonempty M] : ∃ ℓ : EmbeddedLoop S, IsNullLoop ℓ := by
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨i, hi⟩ := S.cover p
  have hmem : (S.chart i) p ∈ (S.chart i).target := (S.chart i).map_source hi
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((S.chart i).open_target.mem_nhds hmem)
  exact ⟨circleLoop S i _ r hr hball, chainIntegral_circleLoop i _ r hr hball⟩

/-! ### Extending a marking by null loops -/

variable {κ : Type w} [Fintype κ]

/-- A marking with `n` further pairs `(aₖ, bₖ) = (ℓ, ℓ)` of a null loop appended. -/
def SymplecticMarking.extendNull (m : SymplecticMarking S κ) (ℓ : EmbeddedLoop S)
    (hℓ : IsNullLoop ℓ) (n : ℕ) : SymplecticMarking S (κ ⊕ Fin n) where
  a := Sum.elim m.a fun _ => ℓ
  b := Sum.elim m.b fun _ => ℓ
  holo_alt f g := by
    have hℓ' : ∀ f, chainIntegral S ℓ.toChartLoop f = 0 := hℓ
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hℓ', mul_zero, sub_zero,
      Finset.sum_const_zero, add_zero]
    exact m.holo_alt f g
  inner_eq P f g := by
    have hℓ' : ∀ f, chainIntegral S ℓ.toChartLoop f = 0 := hℓ
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hℓ', map_zero, mul_zero, sub_zero,
      Finset.sum_const_zero, add_zero]
    exact m.inner_eq P f g
  generates γ := by
    have hℓ' : ∀ f, chainIntegral S ℓ.toChartLoop f = 0 := hℓ
    obtain ⟨u, v, h⟩ := m.generates γ
    refine ⟨Sum.elim u 0, Sum.elim v 0, fun f => ?_⟩
    rw [Fintype.sum_sum_type, h f]
    simp [hℓ']

/-- **The MT5D target fails for general markings**: on a nonempty surface with one marking there
is a marking (with `genus S + 1` null pairs appended) whose rank exceeds the genus. -/
theorem exists_marking_genus_lt_card [Nonempty M] (m : SymplecticMarking S κ) :
    ∃ _ : SymplecticMarking S (κ ⊕ Fin (genus S + 1)),
      genus S < Fintype.card (κ ⊕ Fin (genus S + 1)) := by
  obtain ⟨ℓ, hℓ⟩ := exists_nullLoop S
  refine ⟨m.extendNull ℓ hℓ _, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Directly: an extended marking (with at least one null pair) never has `HarmonicPeriodsExist`,
since every holomorphic period on the new loop is `0`, not the prescribed `1`. -/
theorem not_harmonicPeriodsExist_extendNull [DecidableEq κ] (m : SymplecticMarking S κ)
    (ℓ : EmbeddedLoop S) (hℓ : IsNullLoop ℓ) (n : ℕ) :
    ¬ HarmonicPeriodsExist S (m.extendNull ℓ hℓ (n + 1)) := by
  intro h
  obtain ⟨f, hf⟩ := h (Sum.elim 0 fun _ => 1) 0
  have h1 := (hf (Sum.inr 0)).1
  change (chainIntegral S ℓ.toChartLoop f).re = 1 at h1
  rw [hℓ f, Complex.zero_re] at h1
  exact zero_ne_one h1

/-- The extended marking with `genus S + 1` null pairs: `GenusEqMarkingCard` fails. -/
theorem not_genusEqMarkingCard_extendNull (m : SymplecticMarking S κ)
    (ℓ : EmbeddedLoop S) (hℓ : IsNullLoop ℓ) :
    ¬ GenusEqMarkingCard S (m.extendNull ℓ hℓ (genus S + 1)) := by
  intro h
  rw [GenusEqMarkingCard, Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- The extended marking (with at least one null pair) violates `DeRhamPeriodsExist`: the forced
periods `1` on `a` and `0` on `b = a` contradict each other. So D4's output is a genuine
hypothesis on the marking, not a consequence of (α)–(γ). -/
theorem not_deRhamPeriodsExist_extendNull [DecidableEq κ] (m : SymplecticMarking S κ)
    (ℓ : EmbeddedLoop S) (hℓ : IsNullLoop ℓ) (n : ℕ) :
    ¬ DeRhamPeriodsExist S (m.extendNull ℓ hℓ (n + 1)) := by
  intro h
  obtain ⟨α, -, hα⟩ := h (Sum.elim 0 fun _ => 1) 0
  have h1 := (hα (Sum.inr 0)).1
  have h2 := (hα (Sum.inr 0)).2
  change α.chainPeriod ℓ.chain = 1 at h1
  change α.chainPeriod ℓ.chain = 0 at h2
  rw [h1] at h2
  exact one_ne_zero h2

end ArithCoh.Theta
