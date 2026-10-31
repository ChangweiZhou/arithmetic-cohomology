module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0Assembly
public import Mathlib.Analysis.Complex.Liouville

/-!
# Holomorphic one-forms on the Tate fibre `tFib τ`: every form is `c · dζ`

On Codex's differential atlas `tFib τ` of `Fiber tateBase τ` (exterior charts `inl i`, neck chart
`inr ()`):

* `tU τ a`: the multiplicative coordinate `u` read in chart `a` (`u = 2z` through the reference
  exterior chart `chartN`, `u = z₁` in the neck chart); `tU_tateE`: `tateE τ (u) = tateMap τ p`;
* `tDZ τ : holForms (tFib τ)`: the flat form `dζ = du/(2πi u)`, coefficient
  `tU'/(2πi tU)` (`tDZCoeff`); `tDZCoeff_eq_deriv`: in the combined atlas it is exactly the
  derivative of the transition to every pulled-back torus chart `ζ_k`;
* **`tFib_holForm_eq_smul`**: every holomorphic form is `c • tDZ τ` (Liouville: `f/dζ` is a
  well-defined continuous function on the fibre, holomorphic in the flat coordinate of
  `ℂ → ℂ/(ℤ + τ′ℤ) ≅ Fiber`, hence constant).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Real

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus

variable (τ : Parameter)

/-! ### The multiplicative coordinate in each chart -/

/-- The multiplicative coordinate `u` read in chart `a`. -/
def tU : tateP1Atlas.ι ⊕ Unit → ℂ → ℂ
  | Sum.inl i => fun z => 2 * transition (tFib τ).chart (Sum.inl i) (Sum.inl tateNref) z
  | Sum.inr _ => fun z => z

theorem tFib_inl_source_subset (i : tateP1Atlas.ι) :
    ((tFib τ).chart (Sum.inl i)).source ⊆ ((tFib τ).chart (Sum.inl tateNref)).source :=
  tateD_inl_source_subset τ i

theorem mem_trans_Nref_source (i : tateP1Atlas.ι) {z : ℂ}
    (hz : z ∈ ((tFib τ).chart (Sum.inl i)).target) :
    z ∈ (transition (tFib τ).chart (Sum.inl i) (Sum.inl tateNref)).source :=
  ⟨hz, tFib_inl_source_subset τ i (((tFib τ).chart (Sum.inl i)).map_target hz)⟩

theorem tU_hasDerivAt (a : tateP1Atlas.ι ⊕ Unit) {z : ℂ} (hz : z ∈ ((tFib τ).chart a).target) :
    HasDerivAt (tU τ a) (deriv (tU τ a) z) z := by
  cases a with
  | inl i =>
    have h := (transition_hasDerivAt (tFib τ).chart (tFib τ).holo (Sum.inl i) (Sum.inl tateNref)
      (mem_trans_Nref_source τ i hz)).const_mul (2 : ℂ)
    exact h.differentiableAt.hasDerivAt
  | inr u => exact (hasDerivAt_id z).differentiableAt.hasDerivAt

theorem tU_differentiableOn (a : tateP1Atlas.ι ⊕ Unit) :
    DifferentiableOn ℂ (tU τ a) ((tFib τ).chart a).target :=
  fun _ hz => (tU_hasDerivAt τ a hz).differentiableAt.differentiableWithinAt

theorem mem_neck_of_target {z : ℂ} (hz : z ∈ ((tFib τ).chart (Sum.inr ())).target) :
    z ∈ τ.neck := by
  change z ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target at hz
  rwa [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] at hz

theorem tU_inl_eq (i : tateP1Atlas.ι) (z : ℂ) :
    ∃ x : tateBase.exterior, ((tFib τ).chart (Sum.inl i)).symm z = exteriorInclusion tateBase τ x ∧
      tU τ (Sum.inl i) z = 2 * extCoord x := by
  refine ⟨(extP1.chart i).symm z, tFib_inl_symm τ i z, ?_⟩
  change 2 * (tFib τ).chart (Sum.inl tateNref) (((tFib τ).chart (Sum.inl i)).symm z) = _
  rw [tFib_inl_symm, tFib_Nref_apply_exterior]

/-- **The multiplicative coordinate represents the Tate map.** -/
theorem tU_tateE (a : tateP1Atlas.ι ⊕ Unit) {z : ℂ} (hz : z ∈ ((tFib τ).chart a).target) :
    tateE τ (tU τ a z) = tateMap τ (((tFib τ).chart a).symm z) := by
  cases a with
  | inl i =>
    obtain ⟨x, hx, hu⟩ := tU_inl_eq τ i z
    rw [hu, hx, tateMap_exterior]
  | inr u =>
    cases u
    have hn := mem_neck_of_target τ hz
    rw [tFib_inr_symm τ hn, tateMap_neck]
    rfl

theorem tU_ne_zero (a : tateP1Atlas.ι ⊕ Unit) {z : ℂ} (hz : z ∈ ((tFib τ).chart a).target) :
    tU τ a z ≠ 0 := by
  cases a with
  | inl i =>
    obtain ⟨x, -, hu⟩ := tU_inl_eq τ i z
    rw [hu]
    exact mul_ne_zero two_ne_zero (extCoord_ne_zero x)
  | inr u =>
    exact neck_ne_zero τ ⟨z, mem_neck_of_target τ hz⟩

/-! ### The flat form `dζ = du/(2πi u)` -/

/-- The coefficient `u'/(2πi u)` of `dζ` in chart `a`. -/
def tDZCoeff (a : tateP1Atlas.ι ⊕ Unit) (z : ℂ) : ℂ :=
  deriv (tU τ a) z / (2 * π * Complex.I * tU τ a z)

/-- The pulled-back torus charts cover the fibre. -/
theorem tateChart_cover (p : Fiber tateBase τ) : ∃ k, p ∈ (tateChart τ k).source := by
  obtain ⟨k, hk⟩ := (torusAtlas (tateA τ) (tateB τ) (tateB_pos τ)).cover (tateMap τ p)
  exact ⟨k, (mem_tateChart_source τ k).mpr hk⟩

/-- **`dζ` is the derivative of the transition to any torus chart.** -/
theorem tDZCoeff_eq_deriv (a : tateP1Atlas.ι ⊕ Unit) (k : Bool × Bool) {z : ℂ}
    (hz : z ∈ ((tFib τ).chart a).target)
    (hk : ((tFib τ).chart a).symm z ∈ (tateChart τ k).source) :
    tDZCoeff τ a z = deriv (transition (tateCombChart τ) (Sum.inl a) (Sum.inr k)) z := by
  set p := ((tFib τ).chart a).symm z with hp
  have hpa : p ∈ ((tFib τ).chart a).source := ((tFib τ).chart a).map_target hz
  have hzp : (tFib τ).chart a p = z := ((tFib τ).chart a).right_inv hz
  cases a with
  | inl i =>
    have hN : p ∈ (tateD τ (Sum.inl tateNref)).source := tFib_inl_source_subset τ i hpa
    have hij : z ∈ (transition (tateCombChart τ) (Sum.inl (Sum.inl i))
        (Sum.inl (Sum.inl tateNref))).source := mem_trans_Nref_source τ i hz
    have hik : z ∈ (transition (tateCombChart τ) (Sum.inl (Sum.inl i)) (Sum.inr k)).source :=
      ⟨hz, hk⟩
    have hc := transition_deriv_cocycle (tateCombChart τ) (tateCombChart_holo τ)
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl tateNref)) (Sum.inr k) hij hik
    have hT : transition (tateCombChart τ) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl tateNref)) z =
        tateZN τ p := rfl
    rw [hT, tateComb_deriv_Nref τ k ⟨hN, hk⟩] at hc
    rw [hc]
    have hd : deriv (tU τ (Sum.inl i)) z =
        2 * deriv (transition (tFib τ).chart (Sum.inl i) (Sum.inl tateNref)) z := by
      have h := (transition_hasDerivAt (tFib τ).chart (tFib τ).holo (Sum.inl i) (Sum.inl tateNref)
        (mem_trans_Nref_source τ i hz)).const_mul (2 : ℂ)
      exact h.deriv
    have hu : tU τ (Sum.inl i) z = 2 * tateZN τ p := rfl
    have hz0 : tateZN τ p ≠ 0 := by
      have := tU_ne_zero τ (Sum.inl i) hz
      rw [hu] at this
      exact right_ne_zero_of_mul this
    rw [tDZCoeff, hd, hu]
    change 2 * deriv (transition (tateCombChart τ) (Sum.inl (Sum.inl i))
        (Sum.inl (Sum.inl tateNref))) z / (2 * π * Complex.I * (2 * tateZN τ p)) = _
    have := two_pi_I_ne_zero
    field_simp
  | inr u =>
    cases u
    have h := tateComb_deriv_neck τ k ⟨hpa, hk⟩
    have hzn : tateZn τ p = z := hzp
    rw [hzn] at h
    rw [h, tDZCoeff]
    have hd : deriv (tU τ (Sum.inr ())) z = 1 := deriv_id z
    rw [hd]
    rfl

theorem tDZCoeff_ne_zero (a : tateP1Atlas.ι ⊕ Unit) {z : ℂ} (hz : z ∈ ((tFib τ).chart a).target) :
    tDZCoeff τ a z ≠ 0 := by
  obtain ⟨k, hk⟩ := tateChart_cover τ (((tFib τ).chart a).symm z)
  rw [tDZCoeff_eq_deriv τ a k hz hk]
  exact transition_deriv_ne_zero (tateCombChart τ) (tateCombChart_holo τ) _ _ ⟨hz, hk⟩

theorem tDZCoeff_differentiableOn (a : tateP1Atlas.ι ⊕ Unit) :
    DifferentiableOn ℂ (tDZCoeff τ a) ((tFib τ).chart a).target := by
  have ho := ((tFib τ).chart a).open_target
  have h1 : DifferentiableOn ℂ (deriv (tU τ a)) ((tFib τ).chart a).target :=
    (tU_differentiableOn τ a).deriv ho
  exact h1.div ((tU_differentiableOn τ a).const_mul _) fun z hz =>
    mul_ne_zero two_pi_I_ne_zero (tU_ne_zero τ a hz)

/-- The cocycle of `dζ`. -/
theorem tDZCoeff_cocycle (a b : tateP1Atlas.ι ⊕ Unit) {z : ℂ}
    (hz : z ∈ (transition (tFib τ).chart a b).source) :
    tDZCoeff τ a z = deriv (transition (tFib τ).chart a b) z *
      tDZCoeff τ b (transition (tFib τ).chart a b z) := by
  set p := ((tFib τ).chart a).symm z
  obtain ⟨k, hk⟩ := tateChart_cover τ p
  have hpb : p ∈ ((tFib τ).chart b).source := hz.2
  have hTz : transition (tFib τ).chart a b z ∈ ((tFib τ).chart b).target :=
    ((tFib τ).chart b).map_source hpb
  have hTp : ((tFib τ).chart b).symm (transition (tFib τ).chart a b z) = p :=
    ((tFib τ).chart b).left_inv hpb
  rw [tDZCoeff_eq_deriv τ a k hz.1 hk, tDZCoeff_eq_deriv τ b k hTz (by rw [hTp]; exact hk)]
  have hc := transition_deriv_cocycle (tateCombChart τ) (tateCombChart_holo τ)
    (Sum.inl a) (Sum.inl b) (Sum.inr k) hz ⟨hz.1, hk⟩
  rw [hc, mul_comm]
  rfl

open scoped Classical in
/-- **The flat form `dζ`** on Codex's atlas of the Tate fibre. -/
def tDZ : ArithCoh.Theta.holForms (tFib τ) :=
  ⟨fun a z => if z ∈ ((tFib τ).chart a).target then tDZCoeff τ a z else 0, by
    refine ⟨fun a => (tDZCoeff_differentiableOn τ a).congr (fun z hz => if_pos hz),
      fun a z hz => if_neg hz, fun a b z hz => ?_⟩
    have hTz : transition (tFib τ).chart a b z ∈ ((tFib τ).chart b).target :=
      ((tFib τ).chart b).map_source hz.2
    have hz1 : z ∈ ((tFib τ).chart a).target := hz.1
    simp only
    rw [if_pos hz1, if_pos hTz, ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz]
    exact tDZCoeff_cocycle τ a b hz⟩

theorem tDZ_apply {a : tateP1Atlas.ι ⊕ Unit} {z : ℂ} (hz : z ∈ ((tFib τ).chart a).target) :
    (tDZ τ).1 a z = tDZCoeff τ a z := by
  classical
  simp [tDZ, hz]

/-! ### Liouville: every holomorphic form is `c • dζ` -/

variable (f : ArithCoh.Theta.holForms (tFib τ))

/-- A chart around each point. -/
def tPtChart (p : Fiber tateBase τ) : tateP1Atlas.ι ⊕ Unit := Classical.choose ((tFib τ).cover p)

theorem tPtChart_mem (p : Fiber tateBase τ) : p ∈ ((tFib τ).chart (tPtChart τ p)).source :=
  Classical.choose_spec ((tFib τ).cover p)

/-- The chart quotient `f_a / dζ_a`. -/
def tQuot (a : tateP1Atlas.ι ⊕ Unit) (z : ℂ) : ℂ := f.1 a z / tDZCoeff τ a z

/-- The function `f / dζ` on the fibre. -/
def tFormFun (p : Fiber tateBase τ) : ℂ :=
  tQuot τ f (tPtChart τ p) ((tFib τ).chart (tPtChart τ p) p)

theorem tQuot_transition (a b : tateP1Atlas.ι ⊕ Unit) {z : ℂ}
    (hz : z ∈ (transition (tFib τ).chart a b).source) :
    tQuot τ f a z = tQuot τ f b (transition (tFib τ).chart a b z) := by
  have h0 := f.2.2.2 a b z hz
  rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz] at h0
  have hT := transition_deriv_ne_zero (tFib τ).chart (tFib τ).holo a b hz
  have hTz : transition (tFib τ).chart a b z ∈ ((tFib τ).chart b).target :=
    ((tFib τ).chart b).map_source hz.2
  have hw := tDZCoeff_ne_zero τ b hTz
  unfold tQuot
  rw [h0, tDZCoeff_cocycle τ a b hz]
  field_simp

theorem tFormFun_eq (a : tateP1Atlas.ι ⊕ Unit) {p : Fiber tateBase τ}
    (hp : p ∈ ((tFib τ).chart a).source) :
    tFormFun τ f p = tQuot τ f a ((tFib τ).chart a p) := by
  set b := tPtChart τ p
  have hb := tPtChart_mem τ p
  have hz : (tFib τ).chart b p ∈ (transition (tFib τ).chart b a).source := by
    refine ⟨((tFib τ).chart b).map_source hb, ?_⟩
    change ((tFib τ).chart b).symm ((tFib τ).chart b p) ∈ ((tFib τ).chart a).source
    rw [((tFib τ).chart b).left_inv hb]
    exact hp
  rw [tFormFun, tQuot_transition τ f b a hz]
  change tQuot τ f a ((tFib τ).chart a (((tFib τ).chart b).symm ((tFib τ).chart b p))) = _
  rw [((tFib τ).chart b).left_inv hb]

theorem tQuot_differentiableOn (a : tateP1Atlas.ι ⊕ Unit) :
    DifferentiableOn ℂ (tQuot τ f a) ((tFib τ).chart a).target :=
  (f.2.1 a).div (tDZCoeff_differentiableOn τ a) fun _ hz => tDZCoeff_ne_zero τ a hz

theorem tFormFun_continuous : Continuous (tFormFun τ f) := by
  rw [continuous_iff_continuousAt]
  intro p
  set a := tPtChart τ p
  have hp := tPtChart_mem τ p
  have hev : tFormFun τ f =ᶠ[𝓝 p] fun q => tQuot τ f a ((tFib τ).chart a q) := by
    filter_upwards [((tFib τ).chart a).open_source.mem_nhds hp] with q hq
    exact tFormFun_eq τ f a hq
  refine ContinuousAt.congr ?_ hev.symm
  exact (((tQuot_differentiableOn τ f a).differentiableAt
    (((tFib τ).chart a).open_target.mem_nhds (((tFib τ).chart a).map_source hp))).continuousAt).comp
    (((tFib τ).chart a).continuousAt hp)

theorem tateChart_symm_apply' (k : Bool × Bool) (w : ℂ) :
    (tateChart τ k).symm w =
      (tateHomeomorph τ).symm ((torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).symm w) := rfl

theorem tFormFun_proj_differentiable :
    Differentiable ℂ (fun W => tFormFun τ f ((tateHomeomorph τ).symm (torusProj τ W))) := by
  intro W
  set P := torusProj τ W
  set p := (tateHomeomorph τ).symm P
  obtain ⟨k, hk⟩ := (torusAtlas (tateA τ) (tateB τ) (tateB_pos τ)).cover P
  change P ∈ (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).source at hk
  set a := tPtChart τ p
  have hpa := tPtChart_mem τ p
  obtain ⟨c, hc⟩ := torusChart_torusProj_locally τ k hk
  have hU1 : ∀ᶠ W' in 𝓝 W, torusProj τ W' ∈ (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).source :=
    (torusProj_continuous τ).continuousAt.preimage_mem_nhds
      ((torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).open_source.mem_nhds hk)
  have hU2 : ∀ᶠ W' in 𝓝 W, (tateHomeomorph τ).symm (torusProj τ W') ∈ ((tFib τ).chart a).source :=
    ((tateHomeomorph τ).symm.continuous.comp (torusProj_continuous τ)).continuousAt.preimage_mem_nhds
      (((tFib τ).chart a).open_source.mem_nhds hpa)
  have hW : torusChart (tateA τ) (tateB τ) (tateB_pos τ) k P = W + c := hc.self_of_nhds
  have hsymm : ∀ W', torusProj τ W' ∈ (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).source →
      torusChart (tateA τ) (tateB τ) (tateB_pos τ) k (torusProj τ W') = W' + c →
      (tateHomeomorph τ).symm (torusProj τ W') = (tateChart τ k).symm (W' + c) := by
    intro W' h1 h2
    rw [tateChart_symm_apply', ← h2,
      (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).left_inv h1]
  have hev : (fun W' => tFormFun τ f ((tateHomeomorph τ).symm (torusProj τ W'))) =ᶠ[𝓝 W]
      fun W' => tQuot τ f a (transition (tateCombChart τ) (Sum.inr k) (Sum.inl a) (W' + c)) := by
    filter_upwards [hU1, hU2, hc] with W' h1 h2 h3
    rw [tFormFun_eq τ f a h2, hsymm W' h1 h3]
    rfl
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hpk : p ∈ (tateChart τ k).source := by
    rw [mem_tateChart_source, ← tateHomeomorph_apply, Homeomorph.apply_symm_apply]
    exact hk
  have hW' : tateChart τ k p = W + c := by
    rw [tateChart_apply, ← tateHomeomorph_apply, Homeomorph.apply_symm_apply]
    exact hW
  have hsrc : W + c ∈ (transition (tateCombChart τ) (Sum.inr k) (Sum.inl a)).source := by
    rw [← hW']
    refine ⟨(tateChart τ k).map_source hpk, ?_⟩
    change (tateChart τ k).symm (tateChart τ k p) ∈ (tateCombChart τ (Sum.inl a)).source
    rw [(tateChart τ k).left_inv hpk]
    exact hpa
  have hT := (transition_hasDerivAt (tateCombChart τ) (tateCombChart_holo τ) (Sum.inr k)
    (Sum.inl a) hsrc).differentiableAt
  have hTval : transition (tateCombChart τ) (Sum.inr k) (Sum.inl a) (W + c) ∈
      ((tFib τ).chart a).target := (tateCombChart τ (Sum.inl a)).map_source hsrc.2
  have hQ := (tQuot_differentiableOn τ f a).differentiableAt
    (((tFib τ).chart a).open_target.mem_nhds hTval)
  exact (hQ.comp (W + c) hT).comp W (differentiableAt_id.add_const c)

/-- **Liouville on the Tate fibre**: `f / dζ` is constant. -/
theorem tFormFun_const (p : Fiber tateBase τ) :
    tFormFun τ f p = tFormFun τ f ((tateHomeomorph τ).symm (torusProj τ 0)) := by
  have hbd : Bornology.IsBounded
      (range fun W => tFormFun τ f ((tateHomeomorph τ).symm (torusProj τ W))) := by
    refine (isCompact_range ((tFormFun_continuous τ f).comp
      (tateHomeomorph τ).symm.continuous)).isBounded.subset ?_
    rintro _ ⟨W, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨W, hW⟩ := torusProj_surjective τ (tateHomeomorph τ p)
  have hp : (tateHomeomorph τ).symm (torusProj τ W) = p := by
    rw [hW, Homeomorph.symm_apply_apply]
  rw [← hp]
  exact (tFormFun_proj_differentiable τ f).apply_eq_apply_of_bounded hbd _ _

/-- The constant `f / dζ`. -/
def tFormConst : ℂ := tFormFun τ f ((tateHomeomorph τ).symm (torusProj τ 0))

/-- **Every holomorphic form on the Tate fibre is a multiple of `dζ`.** -/
theorem tFib_holForm_eq_smul : f = tFormConst τ f • tDZ τ := by
  apply Subtype.ext
  funext a z
  change f.1 a z = tFormConst τ f * (tDZ τ).1 a z
  by_cases hz : z ∈ ((tFib τ).chart a).target
  · rw [tDZ_apply τ hz]
    have hp : ((tFib τ).chart a).symm z ∈ ((tFib τ).chart a).source :=
      ((tFib τ).chart a).map_target hz
    have h1 := tFormFun_eq τ f a hp
    rw [((tFib τ).chart a).right_inv hz, tFormFun_const] at h1
    unfold tFormConst
    rw [h1]
    unfold tQuot
    have := tDZCoeff_ne_zero τ a hz
    field_simp
  · rw [f.2.2.1 a z hz, (tDZ τ).2.2.1 a z hz, mul_zero]

end ArithCoh.Jorgenson.Degeneration.PairZero
