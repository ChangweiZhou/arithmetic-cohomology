module

public import RequestProject.Theta.Surface.ChordPairing
public import Mathlib.Logic.Equiv.Bool

/-!
# Open chord paths: the multiplicative function with a zero and a pole

Theta's `ChordLoop` handles **closed** chains of chart chords (`Fs` smooth and nonvanishing
everywhere). Here an **open** chord path `P : ChordPath S` runs from `P.src` to `P.tgt`: a finite
family of chart chords whose boundary multiplicities add up to `[v = tgt] − [v = src]`
(`ord_sum`). Its product function `F = Π_k E_k` has a simple zero at `tgt` and a simple pole at
`src`.

* `ChartSeg.loop2 s`: the closed chord loop `s, s⁻¹`; `ChartSeg.thetaS s := (loop2 s).thetaK true`
  is the `(0,1)`-part of `dE_s/E_s`, with `thetaS_integral` (theta's `thetaK_integral`, one chord);
* `F`, `V` (vertices), `Fs` (the smooth extension of `F` off the two ends) with `Fs_ne_zero`,
  `Fs_eq_F` (off `V`), **`Fs_contDiffAt`** (off the ends);
* `Lc i = dFs/Fs` in chart `i`, smooth on `O i` (the chart target minus the ends): `Lc_smooth`,
  `Lc_cocycle`, `Lc_fderiv_symm` (closedness), **`dbarCoefficient_Lc`** (`= Σ_k thetaS`),
  `Lc_eq_zero` (off the chord supports);
* **endpoint behaviour** (`G_local_tgt`, `G_local_src`, `Lc_local`): in any chart at `tgt`,
  `Fs = (w − w₀) K` with `K` smooth nonvanishing, so `dFs/Fs = dw/(w − w₀) + dK/K`; at `src`,
  `Fs = (w − w₀)⁻¹ K` and `dFs/Fs = −dw/(w − w₀) + dK/K`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Archimedean

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}

/-! ### One chord as a closed loop -/

/-- The cutoff of the reversed segment. -/
def SegCutoff.symm {a b : ℂ} (c : SegCutoff a b) : SegCutoff b a where
  χ := c.χ
  smooth := c.smooth
  U := c.U
  isOpen := c.isOpen
  seg_sub := by rw [segment_symm]; exact c.seg_sub
  eq_one := c.eq_one

namespace ChartSeg

/-- The reversed chord. -/
def reverse (s : ChartSeg S) : ChartSeg S where
  i := s.i
  a := s.b
  b := s.a
  c := s.c.symm
  hc := s.hc
  hU := s.hU
  hsupp := s.hsupp

/-- The closed chord loop `s, s⁻¹`. -/
def loop2 (s : ChartSeg S) : ChordLoop S where
  ι := Bool
  next := Equiv.boolNot
  seg := fun b => cond b s s.reverse
  join := by intro k; cases k <;> rfl

/-- The `(0,1)`-part of `dE_s/E_s` in chart `j`. -/
def thetaS (s : ChartSeg S) (j : S.ι) (w : ℂ) : ℂ := s.loop2.thetaK true j w

theorem loop2_V (s : ChartSeg S) : s.loop2.V ⊆ {s.start, s.stop} := by
  intro x hx
  obtain ⟨b, hb⟩ := mem_iUnion.1 hx
  cases b
  · rcases hb with h | h
    · exact Or.inr h
    · exact Or.inl (mem_singleton_iff.2 h)
  · exact hb

theorem thetaS_continuousOn (s : ChartSeg S) (j : S.ι) :
    ContinuousOn (s.thetaS j) (S.chart j).target :=
  s.loop2.thetaK_continuousOn true j

theorem dbar_E_div' (s : ChartSeg S) (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (h1 : (S.chart j).symm w ≠ s.start) (h2 : (S.chart j).symm w ≠ s.stop) :
    dbarCoefficient ((s.E ((S.chart j).symm w))⁻¹ •
      fderiv ℝ (s.E ∘ (S.chart j).symm) w) = s.thetaS j w := by
  have hV : (S.chart j).symm w ∉ s.loop2.V := fun h => by
    rcases s.loop2_V h with h | h
    · exact h1 h
    · exact h2 h
  exact s.loop2.dbar_E_div true j hw hV

/-- **One chord**: `Σ_j ∫ ρ_j thetaS g_j = π (b − a) ∫₀¹ g(segPt)`. -/
theorem thetaS_integral [CompactSpace M] (s : ChartSeg S) (P : ChartPartition S)
    (g : holForms S) :
    ∑ j ∈ @Finset.univ _ S.fintype, ∫ w in (S.chart j).target,
      ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) * s.thetaS j w * g.1 j w =
      Real.pi * (s.b - s.a) * ∫ t in (0 : ℝ)..1, g.1 s.i (segPt s.a s.b t) :=
  s.loop2.thetaK_integral P true g

/-- `thetaS` vanishes off the chord's cutoff support. -/
theorem thetaS_eq_zero (s : ChartSeg S) (j : S.ι) {w : ℂ} (hw : (S.chart j).symm w ∉ s.Kset) :
    s.thetaS j w = 0 := by
  unfold thetaS ChordLoop.thetaK
  split_ifs with h
  · change conj _ * segTheta s.c _ = 0
    rw [segTheta_eq_zero_of_notMem s.c, mul_zero]
    intro ht
    apply hw
    refine ⟨_, ht, ?_⟩
    change (S.chart s.i).symm (S.chart s.i ((S.chart j).symm w)) = _
    exact (S.chart s.i).left_inv h
  · rfl

theorem start_mem_Kset (s : ChartSeg S) : s.start ∈ s.Kset :=
  ⟨s.a, subset_tsupport _ (by
    rw [Function.mem_support, s.c.eq_one _ (s.c.seg_sub (left_mem_segment ℝ _ _))]
    exact one_ne_zero), rfl⟩

theorem stop_mem_Kset (s : ChartSeg S) : s.stop ∈ s.Kset :=
  ⟨s.b, subset_tsupport _ (by
    rw [Function.mem_support, s.c.eq_one _ (s.c.seg_sub (right_mem_segment ℝ _ _))]
    exact one_ne_zero), rfl⟩

end ChartSeg

/-! ### Open chord paths -/

variable (S) in
open scoped Classical in
/-- An open chain of chart chords from `src` to `tgt`: the boundary multiplicities add up to
`[v = tgt] − [v = src]`. -/
structure ChordPath where
  ι : Type
  [fin : Fintype ι]
  seg : ι → ChartSeg S
  src : M
  tgt : M
  src_ne : src ≠ tgt
  ord_sum : ∀ v, ∑ k, (seg k).ord v = (if v = tgt then 1 else 0) - (if v = src then 1 else 0)

attribute [instance] ChordPath.fin

namespace ChordPath

variable (P : ChordPath S)

/-- The two ends. -/
def ends : Set M := {P.src, P.tgt}

theorem ends_finite : P.ends.Finite := (finite_singleton _).insert _

theorem ord_sum_eq_zero {v : M} (hv : v ∉ P.ends) : ∑ k, (P.seg k).ord v = 0 := by
  classical
  have h1 : v ≠ P.tgt := fun h => hv (Or.inr h)
  have h2 : v ≠ P.src := fun h => hv (Or.inl h)
  rw [P.ord_sum v, if_neg h1, if_neg h2, sub_self]

theorem ord_sum_tgt : ∑ k, (P.seg k).ord P.tgt = 1 := by
  classical
  rw [P.ord_sum, if_pos rfl, if_neg P.src_ne.symm, sub_zero]

theorem ord_sum_src : ∑ k, (P.seg k).ord P.src = -1 := by
  classical
  rw [P.ord_sum, if_neg P.src_ne, if_pos rfl, zero_sub]

/-- The product function. -/
def F (x : M) : ℂ := ∏ k, (P.seg k).E x

/-- The vertices. -/
def V : Set M := ⋃ k, {(P.seg k).start, (P.seg k).stop}

theorem V_finite : P.V.Finite :=
  finite_iUnion fun _ => (finite_singleton _).insert _

theorem E_mem_V {k : P.ι} {x : M} (h : x = (P.seg k).start ∨ x = (P.seg k).stop) :
    x ∈ P.V := mem_iUnion.2 ⟨k, by rcases h with h | h <;> simp [h]⟩

theorem mem_V_of_ord_ne {v : M} (h : ∑ k, (P.seg k).ord v ≠ 0) : v ∈ P.V := by
  classical
  by_contra hv
  apply h
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : v ≠ (P.seg k).stop := fun h' => hv (P.E_mem_V (Or.inr h'))
  have h2 : v ≠ (P.seg k).start := fun h' => hv (P.E_mem_V (Or.inl h'))
  simp [ChartSeg.ord, h1, h2]

theorem ends_subset_V : P.ends ⊆ P.V := by
  rintro v (h | h)
  · rw [mem_singleton_iff.1 h] at *
    exact P.mem_V_of_ord_ne (by rw [P.ord_sum_src]; norm_num)
  · exact P.mem_V_of_ord_ne (by rw [mem_singleton_iff.1 h, P.ord_sum_tgt]; norm_num)

/-- The union of the chord cutoff supports. -/
def supp : Set M := ⋃ k, (P.seg k).Kset

theorem isClosed_supp : IsClosed P.supp :=
  isClosed_iUnion_of_finite fun k => (P.seg k).isCompact_Kset.isClosed

theorem V_subset_supp : P.V ⊆ P.supp := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨k, ?_⟩
  rcases hk with h | h
  · rw [h]; exact (P.seg k).start_mem_Kset
  · rw [mem_singleton_iff.1 h]; exact (P.seg k).stop_mem_Kset

/-- **Local form in any chart**: `F = (w − w₀)^{d(v)} · K` on a punctured neighbourhood. -/
theorem F_local_chart (j : S.ι) {v : M} (hv : v ∈ (S.chart j).source) :
    ∃ K : ℂ → ℂ, ContDiffAt ℝ ∞ K (S.chart j v) ∧ K (S.chart j v) ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] (S.chart j v), P.F ((S.chart j).symm w) =
        (w - S.chart j v) ^ (∑ k, (P.seg k).ord v) * K w := by
  choose K hK using fun k => (P.seg k).E_local_form j hv
  refine ⟨fun w => ∏ k, K k w, ?_, Finset.prod_ne_zero_iff.2 fun k _ => (hK k).2.1, ?_⟩
  · have := contDiffAt_prod (t := Finset.univ) (f := fun k w => K k w) fun k _ => (hK k).1
    simpa using this
  · have h := Filter.eventually_all.2 fun k => (hK k).2.2
    filter_upwards [h, self_mem_nhdsWithin] with w hw hww
    have hne : w - S.chart j v ≠ 0 := sub_ne_zero.2 hww
    rw [F, Finset.prod_congr rfl fun k _ => hw k, Finset.prod_mul_distrib,
      ChordLoop.prod_zpow_eq hne]

/-- The local factors at `v` (in the chart `atlasChartIdx S v`). -/
def Kf (v : M) (k : P.ι) : ℂ → ℂ :=
  ((P.seg k).E_local_form (atlasChartIdx S v) (mem_atlasChartIdx S v)).choose

theorem Kf_spec (v : M) (k : P.ι) :
    ContDiffAt ℝ ∞ (P.Kf v k) (S.chart (atlasChartIdx S v) v) ∧
      P.Kf v k (S.chart (atlasChartIdx S v) v) ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] (S.chart (atlasChartIdx S v) v),
        (P.seg k).E ((S.chart (atlasChartIdx S v)).symm w) =
          (w - S.chart (atlasChartIdx S v) v) ^ ((P.seg k).ord v) * P.Kf v k w :=
  ((P.seg k).E_local_form (atlasChartIdx S v) (mem_atlasChartIdx S v)).choose_spec

/-- Off the ends, `F = Π_k K_k` near `v` (punctured). -/
theorem F_local {v : M} (hv : v ∉ P.ends) :
    ∀ᶠ w in 𝓝[≠] (S.chart (atlasChartIdx S v) v),
      P.F ((S.chart (atlasChartIdx S v)).symm w) = ∏ k, P.Kf v k w := by
  have h := Filter.eventually_all.2 fun k => (P.Kf_spec v k).2.2
  filter_upwards [h, self_mem_nhdsWithin] with w hw hww
  have hne : w - S.chart (atlasChartIdx S v) v ≠ 0 := sub_ne_zero.2 hww
  rw [F, Finset.prod_congr rfl fun k _ => hw k, Finset.prod_mul_distrib,
    ChordLoop.prod_zpow_eq hne, P.ord_sum_eq_zero hv, zpow_zero, one_mul]

/-- The smooth extension of `F` (off the ends). -/
def Fs (v : M) : ℂ := ∏ k, P.Kf v k (S.chart (atlasChartIdx S v) v)

theorem Fs_ne_zero (v : M) : P.Fs v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => (P.Kf_spec v k).2.1

theorem prodK_contDiffAt (v : M) :
    ContDiffAt ℝ ∞ (fun w => ∏ k, P.Kf v k w) (S.chart (atlasChartIdx S v) v) := by
  have := contDiffAt_prod (t := Finset.univ) (f := fun k w => P.Kf v k w)
    fun k _ => (P.Kf_spec v k).1
  simpa using this

theorem F_contDiffAt (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (hV : (S.chart j).symm w ∉ P.V) : ContDiffAt ℝ ∞ (P.F ∘ (S.chart j).symm) w := by
  have := contDiffAt_prod (t := Finset.univ) (f := fun k w => (P.seg k).E ((S.chart j).symm w))
    fun k _ => (P.seg k).E_contDiffAt j hw (fun h => hV (P.E_mem_V (Or.inl h)))
      (fun h => hV (P.E_mem_V (Or.inr h)))
  simpa [F, Function.comp_def] using this

/-- `Fs = F` off the vertices. -/
theorem Fs_eq_F {y : M} (hy : y ∉ P.V) : P.Fs y = P.F y := by
  set j := atlasChartIdx S y
  set w₀ := S.chart j y
  have hy' : y ∉ P.ends := fun h => hy (P.ends_subset_V h)
  have hw₀ : w₀ ∈ (S.chart j).target := (S.chart j).map_source (mem_atlasChartIdx S y)
  have hsy : (S.chart j).symm w₀ = y := (S.chart j).left_inv (mem_atlasChartIdx S y)
  have h1 : Tendsto (fun w => ∏ k, P.Kf y k w) (𝓝[≠] w₀) (𝓝 (P.Fs y)) :=
    ((P.prodK_contDiffAt y).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (P.F ∘ (S.chart j).symm) (𝓝[≠] w₀) (𝓝 (P.F y)) := by
    have := ((P.F_contDiffAt j hw₀ (by rwa [hsy])).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {w₀}ᶜ))
    rwa [Function.comp_apply, hsy] at this
  exact tendsto_nhds_unique (h1.congr' ((P.F_local hy').mono fun w hw => hw.symm)) h2

/-- Near any point, the other vertices are absent. -/
theorem eventually_notMem_V (x : M) : ∀ᶠ y in 𝓝[≠] x, y ∉ P.V := by
  have hfin : (P.V \ {x}).Finite := P.V_finite.diff
  have hcl : IsClosed (P.V \ {x}) := hfin.isClosed
  have hx : x ∉ P.V \ {x} := fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hx), self_mem_nhdsWithin]
    with y hy hyx
  exact fun h => hy ⟨h, hyx⟩

/-- Points `symm w`, `w ≠ w₀` near `w₀`, are not vertices. -/
theorem eventually_symm_notMem_V (j : S.ι) {w₀ : ℂ} (hw₀ : w₀ ∈ (S.chart j).target) :
    ∀ᶠ w in 𝓝[≠] w₀, (S.chart j).symm w ∉ P.V := by
  set v := (S.chart j).symm w₀
  have hcont : Tendsto (S.chart j).symm (𝓝[≠] w₀) (𝓝[≠] v) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((S.chart j).continuousAt_symm hw₀).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds ((S.chart j).open_target.mem_nhds hw₀),
        self_mem_nhdsWithin] with w hw hww
      intro h
      exact hww ((S.chart j).symm.injOn hw hw₀ h)
  exact hcont.eventually (P.eventually_notMem_V v)

/-- Off the ends, in the chart at `v`, `Fs = Π_k K_k` near `v`. -/
theorem Fs_local {v : M} (hv : v ∉ P.ends) :
    (P.Fs ∘ (S.chart (atlasChartIdx S v)).symm) =ᶠ[𝓝 (S.chart (atlasChartIdx S v) v)]
      fun w => ∏ k, P.Kf v k w := by
  set j := atlasChartIdx S v
  set w₀ := S.chart j v
  have hw₀ : w₀ ∈ (S.chart j).target := (S.chart j).map_source (mem_atlasChartIdx S v)
  have hsv : (S.chart j).symm w₀ = v := (S.chart j).left_inv (mem_atlasChartIdx S v)
  have hpunct : ∀ᶠ w in 𝓝[≠] w₀, (P.Fs ∘ (S.chart j).symm) w = ∏ k, P.Kf v k w := by
    filter_upwards [P.eventually_symm_notMem_V j hw₀, P.F_local hv] with w hw hF
    rw [Function.comp_apply, P.Fs_eq_F hw, hF]
  have h0 : (P.Fs ∘ (S.chart j).symm) w₀ = ∏ k, P.Kf v k w₀ := by
    rw [Function.comp_apply, hsv]
    rfl
  exact (eventually_nhdsWithin_iff.1 hpunct).mono fun w hw => by
    by_cases h : w = w₀
    · rw [h]; exact h0
    · exact hw h

/-- **`Fs` is smooth in every chart, off the ends.** -/
theorem Fs_contDiffAt (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (hne : (S.chart j).symm w ∉ P.ends) : ContDiffAt ℝ ∞ (P.Fs ∘ (S.chart j).symm) w := by
  set v := (S.chart j).symm w
  set j₀ := atlasChartIdx S v
  have hv0 : v ∈ (S.chart j₀).source := mem_atlasChartIdx S v
  have h0 : ContDiffAt ℝ ∞ (P.Fs ∘ (S.chart j₀).symm) (S.chart j₀ v) :=
    (P.prodK_contDiffAt v).congr_of_eventuallyEq (P.Fs_local hne)
  have hwT : w ∈ (transition S.chart j j₀).source := ⟨hw, hv0⟩
  have hTw : transition S.chart j j₀ w = S.chart j₀ v := rfl
  have hev : (P.Fs ∘ (S.chart j).symm) =ᶠ[𝓝 w]
      (P.Fs ∘ (S.chart j₀).symm) ∘ transition S.chart j j₀ := by
    filter_upwards [(transition S.chart j j₀).open_source.mem_nhds hwT] with u hu
    have h2 : (S.chart j).symm u ∈ (S.chart j₀).source := hu.2
    change P.Fs ((S.chart j).symm u) = P.Fs ((S.chart j₀).symm (S.chart j₀ ((S.chart j).symm u)))
    rw [(S.chart j₀).left_inv h2]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (hTw ▸ h0).comp w (ChartSeg.transition_contDiffAt hwT)

/-! ### The logarithmic derivative -/

/-- The chart representative `Fs ∘ φᵢ⁻¹`. -/
abbrev G (i : S.ι) : ℂ → ℂ := P.Fs ∘ (S.chart i).symm

/-- The chart target minus the two ends. -/
def O (i : S.ι) : Set ℂ := (S.chart i).target ∩ (S.chart i).symm ⁻¹' P.endsᶜ

theorem isOpen_O (i : S.ι) : IsOpen (P.O i) :=
  (S.chart i).continuousOn_symm.isOpen_inter_preimage (S.chart i).open_target
    P.ends_finite.isClosed.isOpen_compl

theorem G_contDiffOn (i : S.ι) : ContDiffOn ℝ ∞ (P.G i) (P.O i) :=
  fun _ hw => (P.Fs_contDiffAt i hw.1 hw.2).contDiffWithinAt

/-- `L = dFs / Fs` in chart `i`. -/
def Lc (i : S.ι) (w : ℂ) : ℂ →L[ℝ] ℂ := (P.G i w)⁻¹ • fderiv ℝ (P.G i) w

theorem Lc_smooth (i : S.ι) : ContDiffOn ℝ ∞ (P.Lc i) (P.O i) := by
  have hd : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (P.G i) w) (P.O i) :=
    (P.G_contDiffOn i).fderiv_of_isOpen (P.isOpen_O i) (m := ∞) (by simp)
  have hinv : ContDiffOn ℝ ∞ (fun w => (P.G i w)⁻¹) (P.O i) :=
    (P.G_contDiffOn i).inv fun w _ => P.Fs_ne_zero _
  exact hinv.smul hd

theorem Lc_cocycle (i j : S.ι) {w : ℂ} (hw : w ∈ (transition S.chart i j).source)
    (hne : (S.chart i).symm w ∉ P.ends) :
    P.Lc i w = (P.Lc j (transition S.chart i j w)).comp
      ((deriv (transition S.chart i j) w) • (1 : ℂ →L[ℝ] ℂ)) := by
  have hτ := transition_hasDerivAt S.chart S.holo i j hw
  have hτz : transition S.chart i j w ∈ (S.chart j).target :=
    ((transition S.chart i j).map_source hw).1
  have hp : (S.chart j).symm (transition S.chart i j w) = (S.chart i).symm w :=
    (S.chart j).left_inv hw.2
  have hfd : fderiv ℝ (P.G i) w = (fderiv ℝ (P.G j) (transition S.chart i j w)).comp
      ((deriv (transition S.chart i j) w) • (1 : ℂ →L[ℝ] ℂ)) := by
    have hev : P.G i =ᶠ[𝓝 w] P.G j ∘ transition S.chart i j := by
      filter_upwards [(transition S.chart i j).open_source.mem_nhds hw] with u hu
      have h2 : (S.chart i).symm u ∈ (S.chart j).source := hu.2
      change P.Fs ((S.chart i).symm u) = P.Fs ((S.chart j).symm ((S.chart j) ((S.chart i).symm u)))
      rw [(S.chart j).left_inv h2]
    rw [hev.fderiv_eq, ← fderiv_eq_deriv_smul_one' hτ.differentiableAt]
    exact fderiv_comp w ((P.Fs_contDiffAt j hτz (by rwa [hp])).differentiableAt (by simp))
      (hτ.differentiableAt.restrictScalars ℝ)
  rw [Lc, Lc, hfd, ContinuousLinearMap.smul_comp]
  simp only [G, Function.comp_apply, hp]

/-- Locally (off the ends), `L = d log (Fs / Fs(z))`. -/
theorem Lc_eventuallyEq_fderiv_log (i : S.ι) {z : ℂ} (hz : z ∈ P.O i) :
    ∃ ℓ : ℂ → ℂ, ContDiffAt ℝ ∞ ℓ z ∧ P.Lc i =ᶠ[𝓝 z] fderiv ℝ ℓ := by
  set c := P.G i z
  have hc : c ≠ 0 := P.Fs_ne_zero _
  have hGc : ContinuousAt (P.G i) z := (P.Fs_contDiffAt i hz.1 hz.2).continuousAt
  have hq : ∀ᶠ w in 𝓝 z, P.G i w * c⁻¹ ∈ slitPlane := by
    have h1 : P.G i z * c⁻¹ ∈ slitPlane := by rw [mul_inv_cancel₀ hc]; exact one_mem_slitPlane
    exact (hGc.mul_const c⁻¹).eventually (isOpen_slitPlane.mem_nhds h1)
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ P.O i ∧ P.G i w * c⁻¹ ∈ slitPlane :=
    ((P.isOpen_O i).eventually_mem hz).and hq
  refine ⟨fun w => Complex.log (P.G i w * c⁻¹), ?_, ?_⟩
  · have hq0 : P.G i z * c⁻¹ ∈ slitPlane := hq.self_of_nhds
    have hlog : ContDiffAt ℝ ∞ Complex.log (P.G i z * c⁻¹) :=
      ((analyticAt_clog hq0).contDiffAt).restrict_scalars ℝ
    exact hlog.comp z ((P.Fs_contDiffAt i hz.1 hz.2).mul contDiffAt_const)
  · have hev : ∀ᶠ w in 𝓝 z, ∀ᶠ u in 𝓝 w, u ∈ P.O i ∧ P.G i u * c⁻¹ ∈ slitPlane :=
      hnear.eventually_nhds
    filter_upwards [hev] with w hw
    have hw0 := hw.self_of_nhds
    have hGd : DifferentiableAt ℝ (P.G i) w :=
      (P.Fs_contDiffAt i hw0.1.1 hw0.1.2).differentiableAt (by simp)
    have hlog := ((hasStrictDerivAt_log hw0.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp w
      (hGd.hasFDerivAt.mul_const c⁻¹)
    change P.Lc i w = fderiv ℝ (Complex.log ∘ fun y => P.G i y * c⁻¹) w
    rw [hlog.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    have hG0 : P.G i w ≠ 0 := P.Fs_ne_zero _
    simp only [Lc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    field_simp

/-- **`dL = 0`** off the ends (symmetric derivative). -/
theorem Lc_fderiv_symm (i : S.ι) {z : ℂ} (hz : z ∈ P.O i) (v w : ℂ) :
    fderiv ℝ (P.Lc i) z v w = fderiv ℝ (P.Lc i) z w v := by
  obtain ⟨ℓ, hℓ, hev⟩ := P.Lc_eventuallyEq_fderiv_log i hz
  rw [hev.fderiv_eq]
  exact hℓ.isSymmSndFDerivAt (by simp; exact (by decide : (2 : WithTop ℕ∞) ≤ ∞)) v w

/-- **Off the vertices, the `(0,1)`-part of `dFs/Fs` is `Σ_k thetaS`.** -/
theorem dbarCoefficient_Lc (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (hV : (S.chart j).symm w ∉ P.V) :
    dbarCoefficient (P.Lc j w) = ∑ k, (P.seg k).thetaS j w := by
  classical
  have hnear : ∀ᶠ u in 𝓝 w, (S.chart j).symm u ∉ P.V :=
    ((S.chart j).continuousAt_symm hw).preimage_mem_nhds
      (P.V_finite.isClosed.isOpen_compl.mem_nhds hV)
  have hev : P.G j =ᶠ[𝓝 w] fun u => ∏ k, (P.seg k).E ((S.chart j).symm u) := by
    filter_upwards [hnear] with u hu
    exact P.Fs_eq_F hu
  have hd : ∀ k ∈ Finset.univ, HasFDerivAt (fun u => (P.seg k).E ((S.chart j).symm u))
      (fderiv ℝ ((P.seg k).E ∘ (S.chart j).symm) w) w := fun k _ =>
    ((P.seg k).E_contDiffAt j hw (fun h => hV (P.E_mem_V (Or.inl h)))
      (fun h => hV (P.E_mem_V (Or.inr h)))).differentiableAt (by simp) |>.hasFDerivAt
  have hprod := HasFDerivAt.finset_prod hd
  have hG : P.G j w = ∏ k, (P.seg k).E ((S.chart j).symm w) := hev.self_of_nhds
  rw [Lc, hev.fderiv_eq, hprod.fderiv, hG, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (P.seg k).dbar_E_div' j hw (fun h => hV (P.E_mem_V (Or.inl h)))
    (fun h => hV (P.E_mem_V (Or.inr h))), smul_smul]
  congr 2
  rw [← Finset.mul_prod_erase Finset.univ (fun l => (P.seg l).E ((S.chart j).symm w))
    (Finset.mem_univ k), mul_inv, mul_assoc, inv_mul_cancel₀
      (Finset.prod_ne_zero_iff.2 fun l _ => (P.seg l).E_ne_zero _), mul_one]

/-- Off the chord supports, `Fs = 1` near the point. -/
theorem G_eventually_one (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (hs : (S.chart j).symm w ∉ P.supp) : P.G j =ᶠ[𝓝 w] fun _ => 1 := by
  have hnear : ∀ᶠ u in 𝓝 w, (S.chart j).symm u ∉ P.supp :=
    ((S.chart j).continuousAt_symm hw).preimage_mem_nhds (P.isClosed_supp.isOpen_compl.mem_nhds hs)
  filter_upwards [hnear] with u hu
  change P.Fs _ = 1
  rw [P.Fs_eq_F fun h => hu (P.V_subset_supp h), F]
  exact Finset.prod_eq_one fun k _ => (P.seg k).E_eq_one fun h => hu (mem_iUnion.2 ⟨k, h⟩)

/-- **`L = 0` off the chord supports.** -/
theorem Lc_eq_zero (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (hs : (S.chart j).symm w ∉ P.supp) : P.Lc j w = 0 := by
  rw [Lc, (P.G_eventually_one j hw hs).fderiv_eq, fderiv_const_apply]
  exact smul_zero (A := ℂ →L[ℝ] ℂ) (_ : ℂ)

/-! ### Behaviour at the ends -/

/-- In any chart at an end `v` with multiplicity `n`, `G = (w − w₀)^n K` (punctured). -/
theorem G_local_end (j : S.ι) {v : M} (hv : v ∈ (S.chart j).source) :
    ∃ K : ℂ → ℂ, ContDiffAt ℝ ∞ K (S.chart j v) ∧ K (S.chart j v) ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] (S.chart j v), P.G j w =
        (w - S.chart j v) ^ (∑ k, (P.seg k).ord v) * K w := by
  obtain ⟨K, hK, hK0, hev⟩ := P.F_local_chart j hv
  refine ⟨K, hK, hK0, ?_⟩
  filter_upwards [hev, P.eventually_symm_notMem_V j ((S.chart j).map_source hv)] with w hw hV
  change P.Fs _ = _
  rw [P.Fs_eq_F hV, hw]

/-- The logarithmic derivative of `(w − w₀)^n K`. -/
theorem Lc_local_of {j : S.ι} {w₀ : ℂ} {n : ℤ} {K : ℂ → ℂ} (hK : ContDiffAt ℝ ∞ K w₀)
    (hK0 : K w₀ ≠ 0) (hev : ∀ᶠ w in 𝓝[≠] w₀, P.G j w = (w - w₀) ^ n * K w) :
    ∀ᶠ w in 𝓝[≠] w₀, P.Lc j w =
      ((n : ℂ) * (w - w₀)⁻¹) • (1 : ℂ →L[ℝ] ℂ) + (K w)⁻¹ • fderiv ℝ K w := by
  have hK1 : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ 1 K w :=
    (hK.of_le (by simp)).eventually (by simp)
  have hKne : ∀ᶠ w in 𝓝 w₀, K w ≠ 0 := hK.continuousAt.eventually_ne hK0
  have hev' : ∀ᶠ w in 𝓝[≠] w₀, ∀ᶠ u in 𝓝 w, P.G j u = (u - w₀) ^ n * K u := by
    have h1 := (eventually_nhdsWithin_iff.1 hev).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hww
    filter_upwards [hw, isOpen_compl_singleton.mem_nhds hww] with u hu hu'
    exact hu hu'
  filter_upwards [hev', nhdsWithin_le_nhds hK1, nhdsWithin_le_nhds hKne, self_mem_nhdsWithin]
    with w hw hKw hKw0 hww
  have hw0 : w - w₀ ≠ 0 := sub_ne_zero.2 hww
  have hpow : HasDerivAt (fun u => (u - w₀) ^ n) ((n : ℂ) * (w - w₀) ^ (n - 1)) w := by
    have := (hasDerivAt_zpow n (w - w₀) (Or.inl hw0)).comp w ((hasDerivAt_id w).sub_const w₀)
    simpa using this
  have hKd : HasFDerivAt K (fderiv ℝ K w) w :=
    (hKw.differentiableAt one_ne_zero).hasFDerivAt
  have hprod : HasFDerivAt (fun u => (u - w₀) ^ n * K u)
      ((w - w₀) ^ n • fderiv ℝ K w + K w • ((ContinuousLinearMap.toSpanSingleton ℂ
        ((n : ℂ) * (w - w₀) ^ (n - 1))).restrictScalars ℝ)) w :=
    (hpow.hasFDerivAt.restrictScalars ℝ).mul hKd
  have hw' : P.G j =ᶠ[𝓝 w] fun u => (u - w₀) ^ n * K u := hw
  have hG : P.G j w = (w - w₀) ^ n * K w := hw'.self_of_nhds
  rw [Lc, hw'.fderiv_eq, hprod.fderiv, hG]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  have hpn : (w - w₀) ^ n ≠ 0 := zpow_ne_zero n hw0
  have hz : (w - w₀) ^ (n - 1) = (w - w₀) ^ n * (w - w₀)⁻¹ := by
    rw [zpow_sub_one₀ hw0]
  rw [hz]
  field_simp
  ring

end ChordPath

end ArithCoh.Theta
