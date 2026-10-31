module

public import RequestProject.Theta.Surface.ChordFunction
public import RequestProject.Theta.Surface.ChartedSpace

/-!
# Closed chord chains and their smooth non-vanishing multiplicative function

A closed chord chain `Γ` (`ChordLoop S`): chords `seg k` over a finite index with a permutation `next`, `stop k = start (next k)`.
Following jacobian-variety (`FChain`, `F`, `Fs`; MIT, https://github.com/tangentproofs/jacobian-variety):

* `ord_sum_eq_zero`: the boundary multiplicities cancel at every point;
* `F = Π_k E_k`; at every point `v`, in the chart `atlasChartIdx v`, `F = Π_k K_k` on a punctured neighbourhood with
  smooth non-vanishing `K_k` (`F_local`);
* `Fs v = Π_k K_k(φ v)`: the smooth extension. `Fs_eq_F` off the vertices; **`Fs_contDiffAt`** (C^∞ in every chart) and
  **`Fs_ne_zero`**.
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Topology ContDiff
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}

variable (S) in
/-- A closed chain of chart chords. -/
structure ChordLoop where
  ι : Type
  [fin : Fintype ι]
  next : ι ≃ ι
  seg : ι → ChartSeg S
  join : ∀ k, (seg k).stop = (seg (next k)).start

attribute [instance] ChordLoop.fin

namespace ChordLoop

variable (Γ : ChordLoop S)

open scoped Classical in
/-- The total boundary multiplicity at `v` is zero. -/
theorem ord_sum_eq_zero (v : M) : ∑ k, (Γ.seg k).ord v = 0 := by
  have h : ∑ k, (if v = (Γ.seg k).stop then (1 : ℤ) else 0) =
      ∑ k, (if v = (Γ.seg k).start then (1 : ℤ) else 0) := by
    simp_rw [Γ.join]
    exact Fintype.sum_equiv Γ.next _ _ fun k => rfl
  simp only [ChartSeg.ord, Finset.sum_sub_distrib]
  rw [h, sub_self]

theorem prod_zpow_eq {ι : Type*} {a : ℂ} (ha : a ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ k ∈ s, a ^ e k = a ^ (∑ k ∈ s, e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ ha, ih]

/-- The product function. -/
def F (x : M) : ℂ := ∏ k, (Γ.seg k).E x

/-- The vertices. -/
def V : Set M := ⋃ k, {(Γ.seg k).start, (Γ.seg k).stop}

theorem V_finite : Γ.V.Finite :=
  finite_iUnion fun _ => (finite_singleton _).insert _

/-- Chart at a point. -/
abbrev jx (v : M) : S.ι := atlasChartIdx S v

theorem mem_jx (v : M) : v ∈ (S.chart (jx v)).source := mem_atlasChartIdx S v

/-- The local factors at `v`. -/
def Kf (v : M) (k : Γ.ι) : ℂ → ℂ :=
  ((Γ.seg k).E_local_form (jx v) (mem_jx v)).choose

theorem Kf_spec (v : M) (k : Γ.ι) :
    ContDiffAt ℝ ∞ (Γ.Kf v k) (S.chart (jx v) v) ∧ Γ.Kf v k (S.chart (jx v) v) ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] (S.chart (jx v) v), (Γ.seg k).E ((S.chart (jx v)).symm w) =
        (w - S.chart (jx v) v) ^ ((Γ.seg k).ord v) * Γ.Kf v k w :=
  ((Γ.seg k).E_local_form (jx v) (mem_jx v)).choose_spec

/-- **Local form**: `F = Π_k K_k` near `v` (punctured). -/
theorem F_local (v : M) :
    ∀ᶠ w in 𝓝[≠] (S.chart (jx v) v), Γ.F ((S.chart (jx v)).symm w) = ∏ k, Γ.Kf v k w := by
  have h := Filter.eventually_all.2 fun k => (Γ.Kf_spec v k).2.2
  filter_upwards [h, self_mem_nhdsWithin] with w hw hww
  have hne : w - S.chart (jx v) v ≠ 0 := sub_ne_zero.2 hww
  rw [F, Finset.prod_congr rfl fun k _ => hw k, Finset.prod_mul_distrib, prod_zpow_eq hne,
    Γ.ord_sum_eq_zero, zpow_zero, one_mul]

/-- The smooth extension of `F`. -/
def Fs (v : M) : ℂ := ∏ k, Γ.Kf v k (S.chart (jx v) v)

theorem Fs_ne_zero (v : M) : Γ.Fs v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => (Γ.Kf_spec v k).2.1

theorem prodK_contDiffAt (v : M) :
    ContDiffAt ℝ ∞ (fun w => ∏ k, Γ.Kf v k w) (S.chart (jx v) v) := by
  have := contDiffAt_prod (t := Finset.univ) (f := fun k w => Γ.Kf v k w)
    fun k _ => (Γ.Kf_spec v k).1
  simpa using this

theorem E_mem_V {k : Γ.ι} {x : M} (h : x = (Γ.seg k).start ∨ x = (Γ.seg k).stop) :
    x ∈ Γ.V := mem_iUnion.2 ⟨k, by rcases h with h | h <;> simp [h]⟩

theorem F_contDiffAt (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (hV : (S.chart j).symm w ∉ Γ.V) : ContDiffAt ℝ ∞ (Γ.F ∘ (S.chart j).symm) w := by
  have := contDiffAt_prod (t := Finset.univ) (f := fun k w => (Γ.seg k).E ((S.chart j).symm w))
    fun k _ => (Γ.seg k).E_contDiffAt j hw (fun h => hV (Γ.E_mem_V (Or.inl h)))
      (fun h => hV (Γ.E_mem_V (Or.inr h)))
  simpa [F, Function.comp_def] using this

/-- `Fs = F` off the vertices. -/
theorem Fs_eq_F {y : M} (hy : y ∉ Γ.V) : Γ.Fs y = Γ.F y := by
  set w₀ := S.chart (jx y) y
  have hw₀ : w₀ ∈ (S.chart (jx y)).target := (S.chart (jx y)).map_source (mem_jx y)
  have hsy : (S.chart (jx y)).symm w₀ = y := (S.chart (jx y)).left_inv (mem_jx y)
  have h1 : Tendsto (fun w => ∏ k, Γ.Kf y k w) (𝓝[≠] w₀) (𝓝 (Γ.Fs y)) :=
    ((Γ.prodK_contDiffAt y).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (Γ.F ∘ (S.chart (jx y)).symm) (𝓝[≠] w₀) (𝓝 (Γ.F y)) := by
    have := ((Γ.F_contDiffAt (jx y) hw₀ (by rwa [hsy])).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {w₀}ᶜ))
    rwa [Function.comp_apply, hsy] at this
  exact tendsto_nhds_unique (h1.congr' ((Γ.F_local y).mono fun w hw => hw.symm)) h2

/-- Near any point, the other vertices are absent. -/
theorem eventually_notMem_V (x : M) : ∀ᶠ y in 𝓝[≠] x, y ∉ Γ.V := by
  have hfin : (Γ.V \ {x}).Finite := Γ.V_finite.diff
  have hcl : IsClosed (Γ.V \ {x}) := hfin.isClosed
  have hx : x ∉ Γ.V \ {x} := fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hx), self_mem_nhdsWithin]
    with y hy hyx
  exact fun h => hy ⟨h, hyx⟩

/-- In the chart at `v`, `Fs = Π_k K_k` near `v`. -/
theorem Fs_local (v : M) :
    (Γ.Fs ∘ (S.chart (jx v)).symm) =ᶠ[𝓝 (S.chart (jx v) v)] fun w => ∏ k, Γ.Kf v k w := by
  set w₀ := S.chart (jx v) v
  have hw₀ : w₀ ∈ (S.chart (jx v)).target := (S.chart (jx v)).map_source (mem_jx v)
  have hsv : (S.chart (jx v)).symm w₀ = v := (S.chart (jx v)).left_inv (mem_jx v)
  -- points `symm w` with `w ≠ w₀` near `w₀` are not vertices
  have hpre : ∀ᶠ w in 𝓝[≠] w₀, (S.chart (jx v)).symm w ∉ Γ.V := by
    have hcont : Tendsto (S.chart (jx v)).symm (𝓝[≠] w₀) (𝓝[≠] v) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((S.chart (jx v)).continuousAt_symm hw₀).tendsto
        rw [hsv] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds ((S.chart (jx v)).open_target.mem_nhds hw₀),
          self_mem_nhdsWithin] with w hw hww
        intro h
        apply hww
        exact (S.chart (jx v)).symm.injOn hw hw₀ ((show (S.chart (jx v)).symm w = v from h).trans
          hsv.symm)
    exact hcont.eventually (Γ.eventually_notMem_V v)
  have hpunct : ∀ᶠ w in 𝓝[≠] w₀, (Γ.Fs ∘ (S.chart (jx v)).symm) w = ∏ k, Γ.Kf v k w := by
    filter_upwards [hpre, Γ.F_local v] with w hw hF
    rw [Function.comp_apply, Γ.Fs_eq_F hw, hF]
  have h0 : (Γ.Fs ∘ (S.chart (jx v)).symm) w₀ = ∏ k, Γ.Kf v k w₀ := by
    rw [Function.comp_apply, hsv]
    rfl
  exact (eventually_nhdsWithin_iff.1 hpunct).mono fun w hw => by
    by_cases h : w = w₀
    · rw [h]; exact h0
    · exact hw h

/-- **`Fs` is smooth in every chart.** -/
theorem Fs_contDiffAt (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target) :
    ContDiffAt ℝ ∞ (Γ.Fs ∘ (S.chart j).symm) w := by
  set v := (S.chart j).symm w
  set j₀ := jx v
  have hv0 : v ∈ (S.chart j₀).source := mem_jx v
  have hvj : v ∈ (S.chart j).source := (S.chart j).map_target hw
  -- smooth at `chart j₀ v` in chart `j₀`
  have h0 : ContDiffAt ℝ ∞ (Γ.Fs ∘ (S.chart j₀).symm) (S.chart j₀ v) :=
    (Γ.prodK_contDiffAt v).congr_of_eventuallyEq (Γ.Fs_local v)
  -- transfer by the transition `j → j₀`
  have hwT : w ∈ (transition S.chart j j₀).source := ⟨hw, hv0⟩
  have hTw : transition S.chart j j₀ w = S.chart j₀ v := rfl
  have hev : (Γ.Fs ∘ (S.chart j).symm) =ᶠ[𝓝 w]
      (Γ.Fs ∘ (S.chart j₀).symm) ∘ transition S.chart j j₀ := by
    filter_upwards [(transition S.chart j j₀).open_source.mem_nhds hwT] with u hu
    have h2 : (S.chart j).symm u ∈ (S.chart j₀).source := hu.2
    change Γ.Fs ((S.chart j).symm u) = Γ.Fs ((S.chart j₀).symm (S.chart j₀ ((S.chart j).symm u)))
    rw [(S.chart j₀).left_inv h2]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (hTw ▸ h0).comp w (ChartSeg.transition_contDiffAt hwT)

end ChordLoop

end ArithCoh.Theta
