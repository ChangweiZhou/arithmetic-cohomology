module

public import RequestProject.Jorgenson.Degeneration.PairZeroPair
public import Mathlib.Analysis.Complex.Liouville

/-!
# Holomorphic one-forms on P¹ vanish; the empty marking of the genus-0 member of `pairZero`

* `tateP1_holForm_eq_zero`: every junk-free holomorphic one-form on the four-chart atlas
  `tateP1Atlas` of `P¹` is zero (Liouville: in the chart `z` the coefficient is entire and
  `O(|z|⁻²)` at `∞`, because of the transition law `f_N(z) = −z⁻² f_S(1/z)`);
* `tateP1EmptyMarking : SymplecticMarking tateP1Atlas Empty`: the empty marking (all bilinear and
  generation identities are `0 = 0` because `holForms tateP1Atlas = 0`);
* `pairZero_mB₀ : SymplecticMarking pairZero.pair.S₀ pairZero.ι₀` and the member-0 marking
  fields `pairZero_hΩ₀'`, `pairZero_hε₀'` for it.
-/

@[expose] public noncomputable section

open Set Topology Filter
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

namespace ArithCoh.Jorgenson.Degeneration.PairZero

/-- In the two unscaled charts, the transition law of a holomorphic form reads
`f_(s,0)(z) = −z⁻² f_(!s,0)(z⁻¹)` for `z ≠ 0`. -/
theorem tateP1_holForm_inv (f : ArithCoh.Theta.holForms tateP1Atlas) (s : Bool) {z : ℂ}
    (hz : z ≠ 0) :
    f.1 (s, false) z = -(z ^ 2)⁻¹ * f.1 (!s, false) z⁻¹ := by
  have hsrc : z ∈ (transition tateP1Atlas.chart (s, false) (!s, false)).source :=
    (mem_transition_source s (!s) z).mpr (Or.inr hz)
  have hne : s ≠ !s := by cases s <;> decide
  have h := f.2.2.2 (s, false) (!s, false) z hsrc
  rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hsrc] at h
  have hT : (transition tateP1Atlas.chart (s, false) (!s, false) : ℂ → ℂ) =
      transition p1Chart s (!s) := by
    cases s <;> rfl
  rw [hT, deriv_transition_ne hne hz, transition_ne_apply hne hz] at h
  exact h

/-- The coefficient of a holomorphic form in an unscaled chart is entire. -/
theorem tateP1_holForm_differentiable (f : ArithCoh.Theta.holForms tateP1Atlas) (s : Bool) :
    Differentiable ℂ (f.1 (s, false)) := by
  have h := f.2.1 (s, false)
  have ht : (tateP1Atlas.chart (s, false)).target = univ := by
    cases s
    · exact chartN_target
    · exact chartS_target
  rw [ht] at h
  exact differentiableOn_univ.mp h

/-- The coefficient in an unscaled chart vanishes at `∞`. -/
theorem tateP1_holForm_tendsto (f : ArithCoh.Theta.holForms tateP1Atlas) (s : Bool) :
    Tendsto (f.1 (s, false)) (cocompact ℂ) (𝓝 0) := by
  have hc : ContinuousAt (f.1 (!s, false)) 0 :=
    (tateP1_holForm_differentiable f (!s)).continuous.continuousAt
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  set C : ℝ := ‖f.1 (!s, false) 0‖ + 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hR : ∀ᶠ z in cocompact ℂ, max (2 / δ) (Real.sqrt (2 * C / ε) + 1) < ‖z‖ :=
    tendsto_norm_cocompact_atTop.eventually_gt_atTop _
  filter_upwards [hR] with z hzR
  have hz1 : 2 / δ < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hzR
  have hz2 : Real.sqrt (2 * C / ε) + 1 < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hzR
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hz1
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hinv : dist z⁻¹ 0 < δ := by
    rw [dist_zero_right, norm_inv]
    rw [inv_lt_comm₀ hzpos hδ]
    calc δ⁻¹ < 2 / δ := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hδ]
      _ < ‖z‖ := hz1
  have hbd : ‖f.1 (!s, false) z⁻¹‖ ≤ C := by
    have := hb hinv
    rw [dist_eq_norm] at this
    have h2 := norm_le_norm_add_norm_sub' (f.1 (!s, false) z⁻¹) (f.1 (!s, false) 0)
    simp only [C]
    linarith
  rw [dist_zero_right, tateP1_holForm_inv f s hz0, norm_mul, norm_neg, norm_inv, norm_pow]
  have hC : 0 < C := by positivity
  have hsq : 2 * C / ε < ‖z‖ ^ 2 := by
    have hs0 : 0 ≤ Real.sqrt (2 * C / ε) := Real.sqrt_nonneg _
    have h1 : Real.sqrt (2 * C / ε) < ‖z‖ := by linarith
    have h2 := Real.sq_sqrt (show 0 ≤ 2 * C / ε by positivity)
    nlinarith
  have hzsq : 0 < ‖z‖ ^ 2 := by positivity
  calc (‖z‖ ^ 2)⁻¹ * ‖f.1 (!s, false) z⁻¹‖ ≤ (‖z‖ ^ 2)⁻¹ * C :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ < ε := by
        rw [inv_mul_lt_iff₀ hzsq]
        rw [div_lt_iff₀ hε] at hsq
        nlinarith

/-- Liouville in an unscaled chart. -/
theorem tateP1_holForm_unscaled (f : ArithCoh.Theta.holForms tateP1Atlas) (s : Bool) (z : ℂ) :
    f.1 (s, false) z = 0 :=
  (tateP1_holForm_differentiable f s).apply_eq_of_tendsto_cocompact z (tateP1_holForm_tendsto f s)

/-- **Every holomorphic one-form on `P¹` vanishes** (for the atlas `tateP1Atlas`). -/
theorem tateP1_holForm_eq_zero (f : ArithCoh.Theta.holForms tateP1Atlas) : f = 0 := by
  apply Subtype.ext
  funext i z
  change f.1 i z = 0
  by_cases hz : z ∈ (tateP1Atlas.chart i).target
  · obtain ⟨s, hs⟩ := p1Atlas.cover ((tateP1Atlas.chart i).symm z)
    have hsrc : z ∈ (transition tateP1Atlas.chart i (s, false)).source := ⟨hz, hs⟩
    rw [f.2.2.2 i (s, false) z hsrc, tateP1_holForm_unscaled f s, mul_zero]
  · exact f.2.2.1 i z hz

theorem tateP1_holForms_eq_bot : ArithCoh.Theta.holForms tateP1Atlas = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  have := tateP1_holForm_eq_zero ⟨f, hf⟩
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val this

/-- **The genus of `P¹` is `0`** (`tateP1Atlas`). -/
theorem tateP1_genus : ArithCoh.Theta.genus tateP1Atlas = 0 := by
  rw [ArithCoh.Theta.genus_eq_finrank, tateP1_holForms_eq_bot]
  exact finrank_bot ℂ _

/-- **The empty symplectic marking of `P¹`.** -/
def tateP1EmptyMarking : ArithCoh.Theta.SymplecticMarking tateP1Atlas Empty where
  a i := i.elim
  b i := i.elim
  holo_alt _ _ := by simp
  inner_eq P f g := by
    rw [tateP1_holForm_eq_zero f]
    simp [ArithCoh.Theta.formInner]
  generates γ := ⟨fun i => i.elim, fun i => i.elim, fun f => by
    rw [tateP1_holForm_eq_zero f, map_zero]
    simp⟩

/-- `mB₀`: the member-0 marking of `pairZero`. -/
def pairZero_mB₀ : ArithCoh.Theta.SymplecticMarking pairZero.pair.S₀ pairZero.ι₀ :=
  tateP1EmptyMarking

/-- `hm₀`-type fact: the genus of the member-0 base equals the marking cardinality (`0`). -/
theorem pairZero_genus₀ :
    ArithCoh.Theta.genus pairZero.pair.S₀ = Fintype.card pairZero.ι₀ := by
  change ArithCoh.Theta.genus tateP1Atlas = Fintype.card Empty
  rw [tateP1_genus, Fintype.card_empty]

end ArithCoh.Jorgenson.Degeneration.PairZero
