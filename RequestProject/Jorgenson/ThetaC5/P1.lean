module

public import RequestProject.Jorgenson.ThetaC5.Genus
public import RequestProject.Jorgenson.ForwardJorgensonM0P1
public import Mathlib.Analysis.Complex.Liouville

/-!
# C5 on `P¹`: `h⁰(O(−1)) = 0`, the genus-0 fields and the genus-0 base of pair 0

* `eq_zero_of_inv_relation`: an entire `f` with `f z = c z · g (z⁻¹)` (`g` continuous, `c → 0` at
  `∞`) vanishes (Liouville);
* `p1_sections_eq_bot`: a line cocycle on the two-chart atlas `p1Atlas` whose two transition
  coefficients tend to `0` at `∞` has no nonzero section;
* **`p1Spin_h0`**: `(spinCocycle p1Spin).h0 = 0` (the field `p1_h0`);
* **`p1_genus`**, **`p1EmptyMarking`**, **`p1_hm`**: the fields `mP1`, `hmP1`;
* **`tateP1Spin_h0`**: `h⁰ = 0` for `O(−1)` on the four-chart atlas `tateP1Atlas`;
* **`towerC5_hS₀_zero`**, **`towerC5_hR₀_zero`**: `hS₀ 0`, `hR₀ 0` for the tower (the
  genus-0 member of pair 0).
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.ThetaC5

open ArithCoh.Jorgenson.Surface
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v7
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.ThetaRiemannBridge
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry

/-! ### Liouville for an inversion relation -/

theorem eventually_ne_zero_cocompact : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
  (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact

theorem tendsto_inv_cocompact_zero : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

/-- **Liouville for an inversion relation**: an entire `f` with `f z = c z · g z⁻¹` for `z ≠ 0`,
`g` continuous and `c → 0` at `∞`, vanishes. -/
theorem eq_zero_of_inv_relation {f g c : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Continuous g)
    (hc : Tendsto c (cocompact ℂ) (𝓝 0)) (h : ∀ z, z ≠ 0 → f z = c z * g z⁻¹) (z : ℂ) :
    f z = 0 := by
  apply hf.apply_eq_of_tendsto_cocompact z
  have h2 : Tendsto (fun z => c z * g z⁻¹) (cocompact ℂ) (𝓝 (0 * g 0)) :=
    hc.mul ((hg.tendsto 0).comp tendsto_inv_cocompact_zero)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_zero_cocompact] with w hw
  exact (h w hw).symm

/-! ### Line cocycles on the two-chart atlas of `P¹` -/

theorem p1Chart_target (s : Bool) : (p1Chart s).target = univ := by
  cases s
  · exact chartN_target
  · exact chartS_target

/-- **No sections** for a line cocycle on `p1Atlas` whose transition coefficients tend to `0` at
`∞` (e.g. `O(−1)`, `K = O(−2)`). -/
theorem p1_sections_eq_bot (c : ArithCoh.Theta.LineCocycle p1Atlas)
    (hc : ∀ s : Bool, Tendsto (c.coeff s (!s)) (cocompact ℂ) (𝓝 0)) : c.sections = ⊥ := by
  rw [eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  have hd : ∀ s : Bool, Differentiable ℂ (t s) := by
    intro s
    have h := ht.1 s
    change DifferentiableOn ℂ (t s) (p1Chart s).target at h
    rw [p1Chart_target] at h
    exact differentiableOn_univ.mp h
  funext s z
  refine eq_zero_of_inv_relation (hd s) (hd (!s)).continuous (hc s) (fun w hw => ?_) z
  have hne : s ≠ !s := by cases s <;> simp
  have hsrc : w ∈ (transition p1Atlas.chart s (!s)).source :=
    (mem_transition_source s (!s) w).mpr (Or.inr hw)
  have h := ht.2.2 s (!s) w hsrc
  rw [h]
  congr 1
  change t (!s) (transition p1Chart s (!s) w) = _
  rw [transition_ne_apply hne hw]

/-! ### `h⁰(O(−1)) = 0` on `p1Atlas` -/

theorem p1Spin_coeff_ne (s : Bool) {z : ℂ} (hz : z ≠ 0) :
    (spinCocycle p1Spin).coeff s (!s) z =
      (if s then Complex.I else -Complex.I) * z⁻¹ := by
  have hs : z ∈ (transition p1Atlas.chart s (!s)).source :=
    (mem_transition_source s (!s) z).mpr (Or.inr hz)
  change spinLineCoeff p1Spin s (!s) z = _
  rw [spinLineCoeff_of_mem p1Spin s (!s) hs]
  cases s
  · change -Complex.I * chartS (chartN.symm z) = _
    rw [chartN_symm_apply, chartS_coe hz]
    simp
  · change Complex.I * chartN (chartS.symm z) = _
    rw [chartS_symm_apply_ne hz, chartN_coe]
    simp

theorem tendsto_const_mul_inv (a : ℂ) :
    Tendsto (fun z : ℂ => a * z⁻¹) (cocompact ℂ) (𝓝 0) := by
  have := (tendsto_const_nhds (x := a)).mul tendsto_inv_cocompact_zero
  rwa [mul_zero] at this

theorem p1Spin_sections_eq_bot : (spinCocycle p1Spin).sections = ⊥ := by
  refine p1_sections_eq_bot (spinCocycle p1Spin) (fun s => ?_)
  refine (tendsto_const_mul_inv (if s then Complex.I else -Complex.I)).congr' ?_
  filter_upwards [eventually_ne_zero_cocompact] with w hw
  exact (p1Spin_coeff_ne s hw).symm

/-- **`h⁰(P¹, O(−1)) = 0`** (the field `p1_h0`). -/
theorem p1Spin_h0 : (spinCocycle p1Spin).h0 = 0 := by
  unfold ArithCoh.Theta.LineCocycle.h0
  rw [p1Spin_sections_eq_bot, finrank_bot]

/-! ### The genus of `p1Atlas` and its empty marking -/

theorem p1_holForms_eq_bot : ArithCoh.Theta.holForms p1Atlas = ⊥ := by
  refine p1_sections_eq_bot _ (fun s => ?_)
  have hne : s ≠ !s := by cases s <;> simp
  have h : Tendsto (fun z : ℂ => -1 * (z⁻¹ * z⁻¹)) (cocompact ℂ) (𝓝 0) := by
    have := (tendsto_const_nhds (x := (-1 : ℂ))).mul
      (tendsto_inv_cocompact_zero.mul tendsto_inv_cocompact_zero)
    rwa [mul_zero, mul_zero] at this
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero_cocompact] with w hw
  have hsrc : w ∈ (transition p1Atlas.chart s (!s)).source :=
    (mem_transition_source s (!s) w).mpr (Or.inr hw)
  rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hsrc]
  change _ = deriv (transition p1Chart s (!s)) w
  rw [deriv_transition_ne hne hw]
  ring

theorem p1_holForm_eq_zero (f : ArithCoh.Theta.holForms p1Atlas) : f = 0 := by
  have hf : (f : p1Atlas.ι → ℂ → ℂ) ∈ (⊥ : Submodule ℂ (p1Atlas.ι → ℂ → ℂ)) := by
    rw [← p1_holForms_eq_bot]; exact f.2
  exact Subtype.ext ((Submodule.mem_bot ℂ).mp hf)

/-- **The genus of `P¹` (`p1Atlas`) is `0`.** -/
theorem p1_genus : ArithCoh.Theta.genus p1Atlas = 0 := by
  rw [ArithCoh.Theta.genus_eq_finrank, p1_holForms_eq_bot]
  exact finrank_bot ℂ _

/-- **The empty symplectic marking of `p1Atlas`** (the field `mP1`). -/
def p1EmptyMarking : ArithCoh.Theta.SymplecticMarking p1Atlas (Fin 0) where
  a i := i.elim0
  b i := i.elim0
  holo_alt _ _ := by simp
  inner_eq P f g := by
    rw [p1_holForm_eq_zero f]
    simp [ArithCoh.Theta.formInner]
  generates γ := ⟨fun i => i.elim0, fun i => i.elim0, fun f => by
    rw [p1_holForm_eq_zero f, map_zero]
    simp⟩

/-- **`hmP1`.** -/
theorem p1_hm : ArithCoh.Theta.GenusEqMarkingCard p1Atlas p1EmptyMarking := by
  change ArithCoh.Theta.genus p1Atlas = Fintype.card (Fin 0)
  rw [p1_genus, Fintype.card_fin]

/-! ### `h⁰(O(−1)) = 0` on the four-chart atlas `tateP1Atlas` -/

theorem tateP1Spin_coeff_unscaled (k l : Bool) (z : ℂ) :
    (spinCocycle tateP1Spin).coeff (k, false) (l, false) z = (spinCocycle p1Spin).coeff k l z := by
  change spinLineCoeff tateP1Spin (k, false) (l, false) z = spinLineCoeff p1Spin k l z
  by_cases hz : z ∈ (transition p1Atlas.chart k l).source
  · rw [spinLineCoeff_of_mem p1Spin k l hz, spinLineCoeff_of_mem tateP1Spin (k, false) (l, false) hz,
      tateP1Spin_change]
    simp [chartRoot]
    rfl
  · exact ((spinLineAtlas tateP1Spin).coeff_zero (k, false) (l, false) z hz).trans
      ((spinLineAtlas p1Spin).coeff_zero k l z hz).symm

/-- **`h⁰(P¹, O(−1)) = 0`** on `tateP1Atlas`. -/
theorem tateP1Spin_h0 : (spinCocycle tateP1Spin).h0 = 0 := by
  unfold ArithCoh.Theta.LineCocycle.h0
  suffices h : (spinCocycle tateP1Spin).sections = ⊥ by rw [h, finrank_bot]
  rw [eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  -- the unscaled charts are the charts of `p1Atlas`
  have hu : ∀ s z, t (s, false) z = 0 := by
    let t' : p1Atlas.ι → ℂ → ℂ := fun s => t (s, false)
    have ht' : t' ∈ (spinCocycle p1Spin).sections := by
      refine ⟨fun s => ht.1 (s, false), fun s z hz => ht.2.1 (s, false) z hz,
        fun s s' z hz => ?_⟩
      have h := ht.2.2 (s, false) (s', false) z hz
      rw [tateP1Spin_coeff_unscaled] at h
      exact h
    rw [p1Spin_sections_eq_bot] at ht'
    intro s z
    exact congrFun (congrFun ((Submodule.mem_bot ℂ).mp ht') s) z
  funext i z
  change t i z = 0
  by_cases hz : z ∈ (tateP1Atlas.chart i).target
  · obtain ⟨s, hs⟩ := p1Atlas.cover ((tateP1Atlas.chart i).symm z)
    have hsrc : z ∈ (transition tateP1Atlas.chart i (s, false)).source := ⟨hz, hs⟩
    rw [ht.2.2 i (s, false) z hsrc, hu, mul_zero]
  · exact ht.2.1 i z hz

/-! ### Pair 0, member 0 of the tower -/

/-- **`hS₀ 0`**: the genus-0 base of pair 0 has no harmonic spinors. -/
theorem towerC5_hS₀_zero :
    CitedInputs.BaseSpinNoHarmonic (towerSupply7.geom 0).pair.S₀ (towerSupply7.geom 0).pair.hcharts₀
      (towerSupply7.geom 0).pair.A₀ (towerSupply7.geom 0).pair.Q₀ :=
  (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr tateP1Spin_h0

/-- **`hR₀ 0`** (genus 0: vacuous). -/
theorem towerC5_hR₀_zero :
    BaseSpinPointOffW (towerFay7.fay 0).mB₀ (towerC5_hm₀ 0)
      (spinCocycle (towerSupply7.geom 0).pair.Q₀)
      (spinData_spinCocycle (towerSupply7.geom 0).pair.Q₀) := by
  intro hg
  exfalso
  change 0 < ArithCoh.Theta.genus tateP1Atlas at hg
  rw [PairZero.tateP1_genus] at hg
  exact lt_irrefl 0 hg

end ArithCoh.Jorgenson.ThetaC5
