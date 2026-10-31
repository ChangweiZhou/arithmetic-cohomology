module

public import RequestProject.Theta.Analytic.SegmentPompeiu
public import RequestProject.Theta.Surface.DolbeaultReduction
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The multiplicative function of a chart chord on the surface (reusable for L2′ and L3)

Surface part of the per-segment construction of jacobian-variety (`Seg.E`, `E_local`, `E_vertex` in
`Surface/SegmentFn.lean`, MIT licence, https://github.com/tangentproofs/jacobian-variety), re-done on a
`FiniteHolAtlas`.

A `ChartSeg S` is a straight chord `[a, b]` in the target of chart `i`, with a compactly supported cutoff
`χ ≡ 1` near it, supported in the target. Its function `E s : M → ℂ` is `segExp` read in chart `i` and `1` off the
chart source:
* `E_ne_zero`; `E_eq_one` off the compact `Kset`;
* `E_comp_eq`: in any chart `j`, `E ∘ φⱼ⁻¹ = segExp ∘ T` on the overlap (`T` the transition `j → i`);
* `E_contDiffAt`: `C^∞` in every chart away from the two endpoints;
* `E_local_form` (vertex behaviour): at every point `v`, in a chart at `v`,
  `E (φⱼ⁻¹ w) = (w − w₀)^{ord v} · K w` on a punctured neighbourhood, with `K` smooth and non-vanishing at `w₀`,
  `ord v = [v = stop] − [v = start]`.
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Topology ContDiff
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

variable (S) in
/-- A straight chord in a chart, with a cutoff. -/
structure ChartSeg where
  i : S.ι
  a : ℂ
  b : ℂ
  c : SegCutoff a b
  hc : HasCompactSupport c.χ
  hU : c.U ⊆ (S.chart i).target
  hsupp : tsupport c.χ ⊆ (S.chart i).target

namespace ChartSeg

variable (s : ChartSeg S)

/-- The start point. -/
def start : M := (S.chart s.i).symm s.a

/-- The end point. -/
def stop : M := (S.chart s.i).symm s.b

theorem a_mem : s.a ∈ (S.chart s.i).target := s.hU (s.c.seg_sub (left_mem_segment ℝ _ _))

theorem b_mem : s.b ∈ (S.chart s.i).target := s.hU (s.c.seg_sub (right_mem_segment ℝ _ _))

theorem start_ne_stop (hab : s.a ≠ s.b) : s.start ≠ s.stop := fun h =>
  hab ((S.chart s.i).symm.injOn s.a_mem s.b_mem h)

open scoped Classical in
/-- The multiplicative function of the chord. -/
def E (x : M) : ℂ := if x ∈ (S.chart s.i).source then segExp s.c (S.chart s.i x) else 1

/-- The compact set outside which `E = 1`. -/
def Kset : Set M := (S.chart s.i).symm '' tsupport s.c.χ

theorem isCompact_Kset : IsCompact s.Kset :=
  s.hc.isCompact.image_of_continuousOn ((S.chart s.i).continuousOn_symm.mono s.hsupp)

theorem Kset_sub : s.Kset ⊆ (S.chart s.i).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (S.chart s.i).map_target (s.hsupp hz)

theorem E_ne_zero (x : M) : s.E x ≠ 0 := by
  unfold E
  split_ifs
  · exact segExp_ne_zero _ _
  · exact one_ne_zero

/-- A degenerate chord (`a = b`) has `E ≡ 1`. -/
theorem E_eq_one_of_eq (hab : s.a = s.b) (x : M) : s.E x = 1 := by
  unfold E
  split_ifs
  · rw [segExp, segLog, segRatio]
    have hab' : S.chart s.i x - s.a = S.chart s.i x - s.b := by rw [hab]
    rw [hab']
    by_cases hz : S.chart s.i x - s.b = 0
    · rw [hz, div_zero, Complex.log_zero, mul_zero, Complex.exp_zero]
    · rw [div_self hz, Complex.log_one, mul_zero, Complex.exp_zero]
  · rfl

theorem E_eq_one {x : M} (hx : x ∉ s.Kset) : s.E x = 1 := by
  unfold E
  split_ifs with h
  · exact segExp_eq_one _ (image_eq_zero_of_notMem_tsupport fun h' =>
      hx ⟨_, h', (S.chart s.i).left_inv h⟩)
  · rfl

theorem E_comp_eq {j : S.ι} {w : ℂ} (hw : w ∈ (transition S.chart j s.i).source) :
    s.E ((S.chart j).symm w) = segExp s.c (transition S.chart j s.i w) := by
  have h2 : (S.chart j).symm w ∈ (S.chart s.i).source := hw.2
  unfold E
  rw [if_pos h2]
  rfl

theorem transition_contDiffAt {j k : S.ι} {w : ℂ} (hw : w ∈ (transition S.chart j k).source) :
    ContDiffAt ℝ ∞ (transition S.chart j k) w :=
  ((analyticOnNhd_of_mem_complexGroupoid (S.holo j k)) w hw).contDiffAt.restrict_scalars ℝ

theorem transition_apply_eq_iff {j : S.ι} {w : ℂ} (hw : w ∈ (transition S.chart j s.i).source)
    {z : ℂ} (hz : z ∈ (S.chart s.i).target) :
    transition S.chart j s.i w = z ↔ (S.chart j).symm w = (S.chart s.i).symm z := by
  change S.chart s.i ((S.chart j).symm w) = z ↔ _
  constructor
  · rintro rfl
    exact ((S.chart s.i).left_inv hw.2).symm
  · intro h
    rw [h, (S.chart s.i).right_inv hz]

/-- `E` is smooth in every chart away from the endpoints. -/
theorem E_contDiffAt [T2Space M] (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (h1 : (S.chart j).symm w ≠ s.start) (h2 : (S.chart j).symm w ≠ s.stop) :
    ContDiffAt ℝ ∞ (s.E ∘ (S.chart j).symm) w := by
  by_cases hsrc : (S.chart j).symm w ∈ (S.chart s.i).source
  · have hwT : w ∈ (transition S.chart j s.i).source := ⟨hw, hsrc⟩
    have hTa : transition S.chart j s.i w ≠ s.a := fun h =>
      h1 ((s.transition_apply_eq_iff hwT s.a_mem).1 h)
    have hTb : transition S.chart j s.i w ≠ s.b := fun h =>
      h2 ((s.transition_apply_eq_iff hwT s.b_mem).1 h)
    have heq : (s.E ∘ (S.chart j).symm) =ᶠ[𝓝 w] segExp s.c ∘ transition S.chart j s.i := by
      filter_upwards [(transition S.chart j s.i).open_source.mem_nhds hwT] with u hu
      exact s.E_comp_eq hu
    exact ((segExp_contDiffAt s.c hTa hTb).comp w (transition_contDiffAt hwT)).congr_of_eventuallyEq
      heq
  · have hK : (S.chart j).symm w ∉ s.Kset := fun h => hsrc (s.Kset_sub h)
    have hev : (s.E ∘ (S.chart j).symm) =ᶠ[𝓝 w] fun _ => 1 := by
      have := ((S.chart j).continuousAt_symm hw).preimage_mem_nhds
        (s.isCompact_Kset.isClosed.isOpen_compl.mem_nhds hK)
      filter_upwards [this] with u hu
      exact s.E_eq_one hu
    exact contDiffAt_const.congr_of_eventuallyEq hev

open scoped Classical in
/-- The boundary multiplicity at a point. -/
def ord (v : M) : ℤ := (if v = s.stop then 1 else 0) - (if v = s.start then 1 else 0)

theorem dslope_transition_contDiffAt {j : S.ι} {w₀ : ℂ}
    (hw₀ : w₀ ∈ (transition S.chart j s.i).source) :
    ContDiffAt ℝ ∞ (dslope (transition S.chart j s.i) w₀) w₀ := by
  have hs : (transition S.chart j s.i).source ∈ 𝓝 w₀ :=
    (transition S.chart j s.i).open_source.mem_nhds hw₀
  have hd : DifferentiableOn ℂ (transition S.chart j s.i) (transition S.chart j s.i).source :=
    fun w hw => ((analyticOnNhd_of_mem_complexGroupoid (S.holo j s.i)) w hw).differentiableAt
      |>.differentiableWithinAt
  have hd' := (Complex.differentiableOn_dslope hs).2 hd
  exact ((hd'.analyticAt hs).contDiffAt).restrict_scalars ℝ

theorem dslope_transition_ne_zero {j : S.ι} {w₀ : ℂ}
    (hw₀ : w₀ ∈ (transition S.chart j s.i).source) :
    dslope (transition S.chart j s.i) w₀ w₀ ≠ 0 := by
  rw [dslope_same]
  exact transition_deriv_ne_zero S.chart S.holo j s.i hw₀

theorem E_local_form_of_ne [T2Space M] (hab : s.a ≠ s.b) (j : S.ι) {v : M}
    (hv : v ∈ (S.chart j).source) :
    ∃ K : ℂ → ℂ, ContDiffAt ℝ ∞ K (S.chart j v) ∧ K (S.chart j v) ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] (S.chart j v), s.E ((S.chart j).symm w) = (w - S.chart j v) ^ (s.ord v) * K w := by
  set w₀ := S.chart j v
  have hw₀ : w₀ ∈ (S.chart j).target := (S.chart j).map_source hv
  have hsv : (S.chart j).symm w₀ = v := (S.chart j).left_inv hv
  set T := transition S.chart j s.i
  by_cases hstop : v = s.stop
  · -- a simple zero
    have hstart : v ≠ s.start := fun h => s.start_ne_stop hab (h ▸ hstop)
    have hsrc : v ∈ (S.chart s.i).source := by rw [hstop]; exact (S.chart s.i).map_target s.b_mem
    have hwT : w₀ ∈ T.source := ⟨hw₀, show (S.chart j).symm w₀ ∈ _ by rw [hsv]; exact hsrc⟩
    have hTw₀ : T w₀ = s.b := (s.transition_apply_eq_iff hwT s.b_mem).2 (by rw [hsv]; exact hstop)
    have hTa : T w₀ - s.a ≠ 0 := by rw [hTw₀]; exact sub_ne_zero.2 (Ne.symm hab)
    refine ⟨fun w => dslope T w₀ w * (T w - s.a)⁻¹, ?_, ?_, ?_⟩
    · exact (s.dslope_transition_contDiffAt hwT).mul
        (((transition_contDiffAt hwT).sub contDiffAt_const).inv hTa)
    · exact mul_ne_zero (s.dslope_transition_ne_zero hwT) (inv_ne_zero hTa)
    · have hU : T.source ∩ T ⁻¹' s.c.U ∈ 𝓝 w₀ :=
        ((T.continuousOn.isOpen_inter_preimage T.open_source s.c.isOpen)).mem_nhds
          ⟨hwT, show T w₀ ∈ s.c.U by rw [hTw₀]; exact s.c.seg_sub (right_mem_segment ℝ _ _)⟩
      have hne : ∀ᶠ w in 𝓝 w₀, T w - s.a ≠ 0 :=
        ((transition_contDiffAt hwT).continuousAt.sub continuousAt_const).eventually_ne hTa
      filter_upwards [nhdsWithin_le_nhds hU, nhdsWithin_le_nhds hne, self_mem_nhdsWithin]
        with w hwU hwa hww
      have hwb : T w ≠ s.b := by
        intro h
        apply hww
        exact T.injOn hwU.1 hwT (h.trans hTw₀.symm)
      rw [s.E_comp_eq hwU.1, segExp_eq_ratio s.c hwU.2 (sub_ne_zero.1 hwa) hwb, segRatio]
      have hord : s.ord v = 1 := by simp [ord, hstop, Ne.symm (s.start_ne_stop hab)]
      rw [hord, zpow_one]
      have hsl := sub_smul_dslope T w₀ w
      rw [smul_eq_mul, hTw₀] at hsl
      rw [← hsl]
      ring
  · by_cases hstart : v = s.start
    · -- a simple pole
      have hsrc : v ∈ (S.chart s.i).source := by rw [hstart]; exact (S.chart s.i).map_target s.a_mem
      have hwT : w₀ ∈ T.source := ⟨hw₀, show (S.chart j).symm w₀ ∈ _ by rw [hsv]; exact hsrc⟩
      have hTw₀ : T w₀ = s.a := (s.transition_apply_eq_iff hwT s.a_mem).2 (by rw [hsv]; exact hstart)
      have hdne := s.dslope_transition_ne_zero hwT
      refine ⟨fun w => (T w - s.b) * (dslope T w₀ w)⁻¹, ?_, ?_, ?_⟩
      · exact ((transition_contDiffAt hwT).sub contDiffAt_const).mul
          ((s.dslope_transition_contDiffAt hwT).inv hdne)
      · exact mul_ne_zero (by rw [hTw₀]; exact sub_ne_zero.2 hab) (inv_ne_zero hdne)
      · have hU : T.source ∩ T ⁻¹' s.c.U ∈ 𝓝 w₀ :=
          ((T.continuousOn.isOpen_inter_preimage T.open_source s.c.isOpen)).mem_nhds
            ⟨hwT, show T w₀ ∈ s.c.U by rw [hTw₀]; exact s.c.seg_sub (left_mem_segment ℝ _ _)⟩
        have hbne : ∀ᶠ w in 𝓝 w₀, T w ≠ s.b :=
          (transition_contDiffAt hwT).continuousAt.eventually_ne (by rw [hTw₀]; exact hab)
        filter_upwards [nhdsWithin_le_nhds hU, nhdsWithin_le_nhds hbne, self_mem_nhdsWithin]
          with w hwU hwb hww
        have hwa : T w ≠ s.a := by
          intro h
          apply hww
          exact T.injOn hwU.1 hwT (h.trans hTw₀.symm)
        rw [s.E_comp_eq hwU.1, segExp_eq_ratio s.c hwU.2 hwa hwb, segRatio]
        have hord : s.ord v = -1 := by simp [ord, hstart, s.start_ne_stop hab]
        rw [hord, zpow_neg_one]
        have hsl := sub_smul_dslope T w₀ w
        rw [smul_eq_mul, hTw₀] at hsl
        have hw0 : w - w₀ ≠ 0 := sub_ne_zero.2 hww
        rw [← hsl]
        field_simp
    · -- neither endpoint
      refine ⟨s.E ∘ (S.chart j).symm, s.E_contDiffAt j hw₀ (by rwa [hsv]) (by rwa [hsv]),
        s.E_ne_zero _, Eventually.of_forall fun w => ?_⟩
      have hord : s.ord v = 0 := by simp [ord, hstop, hstart]
      rw [hord, zpow_zero, one_mul]
      rfl

/-- **Vertex behaviour**: in a chart at `v`, `E = (w − w₀)^{ord v} · K` on a punctured
neighbourhood, with `K` smooth and non-vanishing at `w₀`. -/
theorem E_local_form [T2Space M] (j : S.ι) {v : M} (hv : v ∈ (S.chart j).source) :
    ∃ K : ℂ → ℂ, ContDiffAt ℝ ∞ K (S.chart j v) ∧ K (S.chart j v) ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] (S.chart j v), s.E ((S.chart j).symm w) = (w - S.chart j v) ^ (s.ord v) * K w := by
  by_cases hab : s.a = s.b
  · have hss : s.start = s.stop := by simp [start, stop, hab]
    refine ⟨fun _ => 1, contDiffAt_const, one_ne_zero, Eventually.of_forall fun w => ?_⟩
    have hord : s.ord v = 0 := by rw [ord, hss, sub_self]
    rw [hord, zpow_zero, one_mul, s.E_eq_one_of_eq hab]
  · exact s.E_local_form_of_ne hab j hv

end ChartSeg

end ArithCoh.Theta
