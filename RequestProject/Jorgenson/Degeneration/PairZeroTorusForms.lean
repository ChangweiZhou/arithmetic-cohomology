module

public import RequestProject.Jorgenson.Degeneration.PairZeroPair
public import Mathlib.Analysis.Complex.Liouville

/-!
# Holomorphic one-forms on the marked flat torus `torusBaseAtlas b hb`

* `torusDW b hb`: the holomorphic form `dW` (coefficient `chartScale i` in chart `i`);
* `torusFormFun f`: for a holomorphic form `f`, the well-defined function `f / dW` on the torus;
* `torus_holForm_eq_smul`: **every holomorphic form is `c • dW`** (Liouville for the doubly
  periodic entire function `(f / dW) ∘ proj`);
* `torusDW_chartChainIntegral`: the period of `dW` along any chart chain is the sum of the flat
  displacements `flat(γₖ(1)) − flat(γₖ(0))`;
* `torusDW_loop_mem_lat`: along a closed chain this is a lattice vector.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.FayBaseTate

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

variable (b : ℝ) (hb : 0 < b)

open scoped Classical in
/-- The holomorphic form `dW` on the marked torus atlas. -/
def torusDW : ArithCoh.Theta.holForms (torusBaseAtlas b hb) :=
  ⟨fun i z => if z ∈ ((torusBaseAtlas b hb).chart i).target then chartScale b i else 0, by
    refine ⟨fun i => (differentiableOn_const (chartScale b i)).congr (fun z hz => if_pos hz),
      fun i z hz => if_neg hz, fun i j z hz => ?_⟩
    have hzj : transition (torusBaseAtlas b hb).chart i j z ∈
        ((torusBaseAtlas b hb).chart j).target :=
      ((torusBaseAtlas b hb).chart j).map_source hz.2
    simp only
    rw [if_pos (show z ∈ ((torusBaseAtlas b hb).chart i).target from hz.1), if_pos hzj, ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz]
    change chartScale b i = deriv (transition (baseChart b hb) i j) z * chartScale b j
    rw [transition_deriv b hb i j hz]
    have := chartScale_ne_zero b hb j
    field_simp⟩

theorem torusDW_apply {i : Idx} {z : ℂ} (hz : z ∈ ((torusBaseAtlas b hb).chart i).target) :
    (torusDW b hb).1 i z = chartScale b i := by
  classical
  simp [torusDW, hz]

/-! ### `f / dW` is a function on the torus -/

/-- The chart quotient `fᵢ / scaleᵢ`. -/
def torusQuot (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb)) (i : Idx) (z : ℂ) : ℂ :=
  f.1 i z / chartScale b i

/-- A chart around each point. -/
def torusPtChart (p : FlatTorus) : Idx := Classical.choose ((torusBaseAtlas b hb).cover p)

theorem torusPtChart_mem (p : FlatTorus) :
    p ∈ (baseChart b hb (torusPtChart b hb p)).source := by
  have := Classical.choose_spec ((torusBaseAtlas b hb).cover p)
  exact this

/-- The function `f / dW` on the torus. -/
def torusFormFun (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb)) (p : FlatTorus) : ℂ :=
  torusQuot b hb f (torusPtChart b hb p) (baseChart b hb (torusPtChart b hb p) p)

theorem torus_holForm_transition (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb))
    (i j : (torusBaseAtlas b hb).ι) {z : ℂ}
    (hz : z ∈ (transition (torusBaseAtlas b hb).chart i j).source) :
    f.1 i z = chartScale b i / chartScale b j *
      f.1 j (transition (torusBaseAtlas b hb).chart i j z) := by
  have h0 := f.2.2.2 i j z hz
  rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz] at h0
  have hd : deriv (transition (torusBaseAtlas b hb).chart i j) z =
      chartScale b i / chartScale b j :=
    transition_deriv b hb i j hz
  rw [hd] at h0
  exact h0

theorem torusQuot_transition (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb))
    (i j : (torusBaseAtlas b hb).ι) {z : ℂ}
    (hz : z ∈ (transition (torusBaseAtlas b hb).chart i j).source) :
    torusQuot b hb f i z = torusQuot b hb f j (transition (torusBaseAtlas b hb).chart i j z) := by
  unfold torusQuot
  rw [torus_holForm_transition b hb f i j hz]
  have hi := chartScale_ne_zero b hb i
  have hj := chartScale_ne_zero b hb j
  field_simp

theorem torusFormFun_chart (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb)) (i : Idx) {z : ℂ}
    (hz : z ∈ (baseChart b hb i).target) :
    torusFormFun b hb f ((baseChart b hb i).symm z) = torusQuot b hb f i z := by
  set p := (baseChart b hb i).symm z
  have hp := torusPtChart_mem b hb p
  have hsrc : z ∈ (transition (baseChart b hb) i (torusPtChart b hb p)).source := ⟨hz, hp⟩
  rw [torusQuot_transition b hb f i _ hsrc]
  rfl

theorem torusFormFun_continuous (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb)) :
    Continuous (torusFormFun b hb f) := by
  rw [continuous_iff_continuousAt]
  intro p
  set i := torusPtChart b hb p
  have hp := torusPtChart_mem b hb p
  have hev : torusFormFun b hb f =ᶠ[𝓝 p] fun q => torusQuot b hb f i (baseChart b hb i q) := by
    filter_upwards [(baseChart b hb i).open_source.mem_nhds hp] with q hq
    rw [← torusFormFun_chart b hb f i ((baseChart b hb i).map_source hq),
      (baseChart b hb i).left_inv hq]
  refine ContinuousAt.congr ?_ hev.symm
  have hd : DifferentiableOn ℂ (torusQuot b hb f i) (baseChart b hb i).target :=
    (f.2.1 i).div_const _
  exact ((hd.differentiableAt ((baseChart b hb i).open_target.mem_nhds
    ((baseChart b hb i).map_source hp))).continuousAt).comp
    ((baseChart b hb i).continuousAt hp)

theorem torusFormFun_proj_differentiable (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb)) :
    Differentiable ℂ (fun W => torusFormFun b hb f (proj b hb W)) := by
  intro W
  obtain ⟨i, hp⟩ : ∃ i, proj b hb W ∈ (baseChart b hb i).source :=
    ⟨_, torusPtChart_mem b hb (proj b hb W)⟩
  set c := fun W' => flat b i (baseChart b hb i (proj b hb W')) - W'
  have hU : ∀ᶠ W' in 𝓝 W, proj b hb W' ∈ (baseChart b hb i).source :=
    (continuous_proj b hb).continuousAt.preimage_mem_nhds
      ((baseChart b hb i).open_source.mem_nhds hp)
  have h1 : ContinuousAt (fun W' => baseChart b hb i (proj b hb W')) W :=
    ContinuousAt.comp (g := baseChart b hb i) ((baseChart b hb i).continuousAt hp)
      (continuous_proj b hb).continuousAt
  have hcont : ContinuousAt c W :=
    (ContinuousAt.comp (g := flat b i) (continuous_flat b i).continuousAt h1).sub
      continuousAt_id
  have hl : ∀ᶠ W' in 𝓝 W, c W' ∈ (lat b hb).lattice := by
    filter_upwards [hU] with W' hW'
    have := proj_flat_chart b hb i hW'
    exact (proj_eq_proj_iff b hb).mp this.symm
  have hconst := eventually_const_of_lat b hb hcont hl
  have hs := chartScale_ne_zero b hb i
  have hev : (fun W' => torusFormFun b hb f (proj b hb W')) =ᶠ[𝓝 W]
      fun W' => torusQuot b hb f i ((W' + c W - chartShift b i) / chartScale b i) := by
    filter_upwards [hU, hconst] with W' hW' hc
    have hz : (W' + c W - chartShift b i) / chartScale b i = baseChart b hb i (proj b hb W') := by
      rw [← hc]
      simp only [c, flat]
      field_simp
      ring
    rw [hz, ← torusFormFun_chart b hb f i ((baseChart b hb i).map_source hW'),
      (baseChart b hb i).left_inv hW']
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hz0 : (W + c W - chartShift b i) / chartScale b i = baseChart b hb i (proj b hb W) := by
    simp only [c, flat]
    field_simp
    ring
  have hd : DifferentiableAt ℂ (torusQuot b hb f i) ((W + c W - chartShift b i) / chartScale b i) := by
    rw [hz0]
    exact ((f.2.1 i).div_const _).differentiableAt ((baseChart b hb i).open_target.mem_nhds
      ((baseChart b hb i).map_source hp))
  exact hd.comp W (((differentiableAt_id.add_const _).sub_const _).div_const _)

/-- **Liouville on the torus**: `f / dW` is constant. -/
theorem torusFormFun_const (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb)) (p : FlatTorus) :
    torusFormFun b hb f p = torusFormFun b hb f (proj b hb 0) := by
  have hb' : Bornology.IsBounded (range fun W => torusFormFun b hb f (proj b hb W)) := by
    refine (isCompact_range (torusFormFun_continuous b hb f)).isBounded.subset ?_
    rintro _ ⟨W, rfl⟩
    exact ⟨_, rfl⟩
  have hp : proj b hb (flat b (torusPtChart b hb p) (baseChart b hb (torusPtChart b hb p) p)) = p :=
    proj_flat_chart b hb _ (torusPtChart_mem b hb p)
  rw [← hp]
  exact (torusFormFun_proj_differentiable b hb f).apply_eq_apply_of_bounded hb' _ _

/-- The constant `f / dW`. -/
def torusFormConst (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb)) : ℂ :=
  torusFormFun b hb f (proj b hb 0)

/-- **Every holomorphic form on the marked torus is a multiple of `dW`.** -/
theorem torus_holForm_eq_smul (f : ArithCoh.Theta.holForms (torusBaseAtlas b hb)) :
    f = torusFormConst b hb f • torusDW b hb := by
  apply Subtype.ext
  funext i z
  change f.1 i z = torusFormConst b hb f * (torusDW b hb).1 i z
  by_cases hz : z ∈ ((torusBaseAtlas b hb).chart i).target
  · rw [torusDW_apply b hb hz]
    have h1 := torusFormFun_chart b hb f i hz
    rw [torusFormFun_const] at h1
    unfold torusFormConst
    rw [h1]
    unfold torusQuot
    have := chartScale_ne_zero b hb i
    field_simp
  · rw [f.2.2.1 i z hz, (torusDW b hb).2.2.1 i z hz, mul_zero]

theorem torusDW_ne_zero : torusDW b hb ≠ 0 := by
  intro h
  have hz : (0 : ℂ) ∈ ((torusBaseAtlas b hb).chart markedFirst).target := by
    have := (torusBase b hb).first_disk
    exact this (Metric.mem_closedBall_self zero_le_one)
  have := congrArg (fun w : ArithCoh.Theta.holForms (torusBaseAtlas b hb) => w.1 markedFirst 0) h
  simp only at this
  rw [torusDW_apply b hb hz] at this
  exact chartScale_ne_zero b hb markedFirst this

/-! ### Periods of `dW` -/

theorem torusDW_period {i : (torusBaseAtlas b hb).ι} {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) ((torusBaseAtlas b hb).chart i).target) :
    period (ArithCoh.Theta.holFormToDifferential _ (torusDW b hb)) i γ =
      flat b i (γ 1) - flat b i (γ 0) := by
  unfold period
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1, deriv γ t •
      coefficient (ArithCoh.Theta.holFormToDifferential _ (torusDW b hb)) i (γ t) =
        chartScale b i * deriv γ t := by
    intro t ht
    rw [ArithCoh.Theta.coefficient_holFormToDifferential, torusDW_apply b hb (hmem ht),
      smul_eq_mul, mul_comm]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hγ.differentiable one_ne_zero).differentiableAt)
      ((hγ.continuous_deriv le_rfl).intervalIntegrable _ _)]
  unfold flat
  ring

/-- **The period of `dW` along a chart chain** is the sum of the flat displacements. -/
theorem torusDW_chartChainIntegral {n : ℕ} (C : ChartChain (torusBaseAtlas b hb) n) :
    ArithCoh.Theta.chartChainIntegral _ C (torusDW b hb) =
      ∑ k, (flat b (C.index k) (C.curve k 1) - flat b (C.index k) (C.curve k 0)) := by
  change C.integral _ = _
  unfold ChartChain.integral
  exact Finset.sum_congr rfl fun k _ => torusDW_period b hb (C.smooth k) (C.mem k)

theorem torus_join_mem_lat {i j : (torusBaseAtlas b hb).ι} {z w : ℂ}
    (h : ((torusBaseAtlas b hb).chart i).symm z = ((torusBaseAtlas b hb).chart j).symm w) :
    flat b i z - flat b j w ∈ (lat b hb).lattice := by
  have h' : proj b hb (flat b i z) = proj b hb (flat b j w) := by
    rw [← baseChart_symm, ← baseChart_symm]
    exact h
  exact (proj_eq_proj_iff b hb).mp h'.symm

/-- **The period of `dW` along a closed chart chain is a lattice vector.** -/
theorem torusDW_loop_mem_lat (γ : ArithCoh.Theta.ChartLoop (torusBaseAtlas b hb)) :
    ArithCoh.Theta.chainIntegral _ γ (torusDW b hb) ∈ (lat b hb).lattice := by
  change ArithCoh.Theta.chartChainIntegral _ γ.chain (torusDW b hb) ∈ _
  rw [torusDW_chartChainIntegral]
  set C := γ.chain
  set P : Fin (γ.len + 1) → ℂ := fun k => flat b (C.index k) (C.curve k 0)
  set Q : Fin (γ.len + 1) → ℂ := fun k => flat b (C.index k) (C.curve k 1)
  have hsum : ∑ k, (Q k - P k) =
      ∑ k : Fin γ.len, (Q k.castSucc - P k.succ) + (Q (Fin.last γ.len) - P 0) := by
    have h1 := Fin.sum_univ_castSucc (fun k => Q k - P k)
    have h2 := Fin.sum_univ_castSucc P
    have h3 := Fin.sum_univ_succ P
    simp only [Finset.sum_sub_distrib] at h1 ⊢
    rw [h1]
    linear_combination h2 - h3
  change ∑ k, (Q k - P k) ∈ _
  rw [hsum]
  refine add_mem (Submodule.sum_mem _ fun k _ => torus_join_mem_lat b hb (C.join k)) ?_
  exact torus_join_mem_lat b hb γ.closed

end ArithCoh.Jorgenson.Degeneration.PairZero
