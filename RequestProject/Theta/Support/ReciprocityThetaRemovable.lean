module

public import RequestProject.Theta.Support.ReciprocityStatements

/-!
# Theta route to reciprocity, layer 0: removable singularities and linear operations on `MeroDiff`

* `regLim f z = limUnder (𝓝[≠] z) f`, and **`regLim_eventuallyEq`**: if `f = g` on a punctured
  neighbourhood of `c` with `g` analytic at `c`, then `regLim f = g` near `c`;
* **`MeroDiff.exists_holForm_of_principal_zero`**: a meromorphic differential whose principal parts
  all vanish *is* a holomorphic form (off its pole set the coefficients agree);
* `MeroDiff.sub`, `MeroDiff.addHol` and the linearity of `MeroDiff.chainIntegral` along chains
  avoiding the poles.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Reciprocity

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Theta

universe u

/-! ### Removable singularities in the plane -/

/-- The punctured limit of `f` at `z`. -/
def regLim (f : ℂ → ℂ) (z : ℂ) : ℂ := limUnder (𝓝[≠] z) f

theorem regLim_eq_of_tendsto {f : ℂ → ℂ} {z a : ℂ} (h : Tendsto f (𝓝[≠] z) (𝓝 a)) :
    regLim f z = a :=
  h.limUnder_eq

theorem regLim_eq_of_continuousAt {f : ℂ → ℂ} {z : ℂ} (h : ContinuousAt f z) :
    regLim f z = f z :=
  regLim_eq_of_tendsto (h.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Removable singularity**: if `f = g` on a punctured neighbourhood of `c` and `g` is analytic at
`c`, then the punctured limit of `f` agrees with `g` near `c`. -/
theorem regLim_eventuallyEq {f g : ℂ → ℂ} {c : ℂ} (hfg : f =ᶠ[𝓝[≠] c] g)
    (hg : AnalyticAt ℂ g c) : regLim f =ᶠ[𝓝 c] g := by
  rw [EventuallyEq, eventually_nhdsWithin_iff] at hfg
  obtain ⟨U, hU, hUo, hcU⟩ := _root_.eventually_nhds_iff.1 hfg
  filter_upwards [hUo.mem_nhds hcU, hg.eventually_analyticAt] with w hwU hwa
  by_cases hwc : w = c
  · subst hwc
    refine regLim_eq_of_tendsto ?_
    have : Tendsto g (𝓝[≠] w) (𝓝 (g w)) := hwa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hUo.mem_nhds hwU] with x hx hxc
    exact (hU x hx hxc).symm
  · refine regLim_eq_of_tendsto ?_
    have : Tendsto g (𝓝[≠] w) (𝓝 (g w)) := hwa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    have hV : U ∩ {c}ᶜ ∈ 𝓝 w := (hUo.inter isOpen_compl_singleton).mem_nhds ⟨hwU, hwc⟩
    filter_upwards [nhdsWithin_le_nhds hV] with x hx
    exact (hU x hx.1 hx.2).symm

theorem analyticAt_regLim {f g : ℂ → ℂ} {c : ℂ} (hfg : f =ᶠ[𝓝[≠] c] g)
    (hg : AnalyticAt ℂ g c) : AnalyticAt ℂ (regLim f) c :=
  hg.congr (regLim_eventuallyEq hfg hg).symm

theorem regLim_eq_self_of_analyticAt {f g : ℂ → ℂ} {c : ℂ} (hfg : f =ᶠ[𝓝[≠] c] g)
    (hg : AnalyticAt ℂ g c) : regLim f c = g c :=
  (regLim_eventuallyEq hfg hg).self_of_nhds

/-! ### Charts near a finite set -/

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}

/-- Near a chart point, the punctured neighbourhood avoids a finite set. -/
theorem eventually_symm_notMem (P : Finset M) (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) :
    ∀ᶠ w in 𝓝[≠] z, (S.chart i).symm w ∉ P := by
  have hall : ∀ x ∈ P, ∀ᶠ w in 𝓝[≠] z, (S.chart i).symm w ≠ x := by
    intro x _
    by_cases hx : x = (S.chart i).symm z
    · subst hx
      rw [eventually_nhdsWithin_iff]
      filter_upwards [(S.chart i).open_target.mem_nhds hz] with w hw hwz heq
      exact hwz ((S.chart i).symm.injOn hw hz heq)
    · have hc : ContinuousAt (S.chart i).symm z := (S.chart i).continuousAt_symm hz
      have : ∀ᶠ w in 𝓝 z, (S.chart i).symm w ∈ ({x}ᶜ : Set M) :=
        hc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (Ne.symm hx))
      exact nhdsWithin_le_nhds this
  filter_upwards [(Filter.eventually_all_finset P).2 hall] with w hw hmem
  exact hw _ hmem rfl

theorem analyticAt_transition (i j : S.ι) {z : ℂ} (hz : z ∈ (transition S.chart i j).source) :
    AnalyticAt ℂ (transition S.chart i j) z :=
  analyticOnNhd_of_mem_complexGroupoid (S.holo i j) z hz

theorem analyticAt_deriv_transition (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    AnalyticAt ℂ (deriv (transition S.chart i j)) z :=
  (analyticOnNhd_of_mem_complexGroupoid (S.holo i j)).deriv z hz

theorem mem_transition_source {i j : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    (hj : (S.chart i).symm z ∈ (S.chart j).source) : z ∈ (transition S.chart i j).source :=
  ⟨hz, hj⟩

theorem transition_apply (i j : S.ι) (z : ℂ) :
    transition S.chart i j z = S.chart j ((S.chart i).symm z) := rfl

theorem symm_transition {i j : S.ι} {z : ℂ} (hz : z ∈ (transition S.chart i j).source) :
    (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
  (S.chart j).left_inv hz.2

theorem transition_mem_target {i j : S.ι} {z : ℂ} (hz : z ∈ (transition S.chart i j).source) :
    transition S.chart i j z ∈ (S.chart j).target :=
  (S.chart j).map_source hz.2

namespace MeroDiff

/-! ### Local form of a differential with vanishing principal parts -/

/-- In **any** chart, a meromorphic differential whose principal part at a pole vanishes agrees
with an analytic function on a punctured neighbourhood. -/
theorem exists_analytic_punctured (η : MeroDiff S)
    (h0 : ∀ p ∈ η.poles, η.res p = 0 ∧ η.dbl p = 0) (i : S.ι) {z : ℂ}
    (hz : z ∈ (S.chart i).target) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ η.coeff i =ᶠ[𝓝[≠] z] g := by
  set x := (S.chart i).symm z
  by_cases hx : x ∈ η.poles
  · set j := atlasChartIdx S x
    set τ := transition S.chart i j
    obtain ⟨G, hGa, hG⟩ := η.principal x hx
    rw [(h0 x hx).1, (h0 x hx).2] at hG
    simp only [zero_mul, zero_add] at hG
    have hzτ : z ∈ τ.source := mem_transition_source hz (mem_atlasChartIdx S x)
    have hτz : τ z = ctr S x := rfl
    refine ⟨fun w => deriv τ w * G (τ w), ?_, ?_⟩
    · refine (analyticAt_deriv_transition i j hzτ).mul ?_
      exact (hτz ▸ hGa).comp (analyticAt_transition i j hzτ)
    · -- `τ` maps the punctured neighbourhood into the punctured neighbourhood of `c`
      have hτt : Tendsto τ (𝓝[≠] z) (𝓝[≠] (ctr S x)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((analyticAt_transition i j hzτ).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
        · rw [eventually_nhdsWithin_iff]
          filter_upwards [τ.open_source.mem_nhds hzτ] with w hw hwz heq
          exact hwz (τ.injOn hw hzτ heq)
      filter_upwards [hτt.eventually hG, eventually_symm_notMem η.poles i hz,
        nhdsWithin_le_nhds (τ.open_source.mem_nhds hzτ)] with w hw hwP hwτ
      rw [η.holOn.cocycle i j w hwτ hwP, hw]
  · exact ⟨η.coeff i, η.holOn.analytic i z hz hx, EventuallyEq.rfl⟩

open scoped Classical in
/-- The holomorphic form attached to a differential with vanishing principal parts. -/
def regCoeff (η : MeroDiff S) (i : S.ι) (z : ℂ) : ℂ :=
  if z ∈ (S.chart i).target then regLim (η.coeff i) z else 0

theorem regCoeff_eventuallyEq (η : MeroDiff S)
    (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z)
    (hfg : η.coeff i =ᶠ[𝓝[≠] z] g) : η.regCoeff i =ᶠ[𝓝 z] g := by
  filter_upwards [regLim_eventuallyEq hfg hg, (S.chart i).open_target.mem_nhds hz] with w hw hwt
  rw [regCoeff, if_pos hwt, hw]

theorem analyticAt_regCoeff (η : MeroDiff S) (h0 : ∀ p ∈ η.poles, η.res p = 0 ∧ η.dbl p = 0)
    (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) : AnalyticAt ℂ (η.regCoeff i) z := by
  obtain ⟨g, hg, hfg⟩ := η.exists_analytic_punctured h0 i hz
  exact hg.congr (η.regCoeff_eventuallyEq i hz hg hfg).symm

theorem regCoeff_eq (η : MeroDiff S) {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    (hzP : (S.chart i).symm z ∉ η.poles) : η.regCoeff i z = η.coeff i z := by
  rw [regCoeff, if_pos hz]
  exact regLim_eq_of_continuousAt (η.holOn.analytic i z hz hzP).continuousAt

theorem regCoeff_punctured (η : MeroDiff S) {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target) :
    η.regCoeff i =ᶠ[𝓝[≠] z] η.coeff i := by
  filter_upwards [eventually_symm_notMem η.poles i hz,
    nhdsWithin_le_nhds ((S.chart i).open_target.mem_nhds hz)] with w hwP hwt
  exact η.regCoeff_eq hwt hwP

/-- **A meromorphic differential with vanishing principal parts is a holomorphic form.** -/
theorem exists_holForm_of_principal_zero (η : MeroDiff S)
    (h0 : ∀ p ∈ η.poles, η.res p = 0 ∧ η.dbl p = 0) :
    ∃ H : holForms S, ∀ i, ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ η.poles →
      H.1 i z = η.coeff i z := by
  refine ⟨⟨η.regCoeff, ?_⟩, fun i z hz hzP => η.regCoeff_eq hz hzP⟩
  refine ⟨fun i z hz => (η.analyticAt_regCoeff h0 i hz).differentiableAt.differentiableWithinAt,
    fun i z hz => by simp only [regCoeff, if_neg hz], fun i j z hz => ?_⟩
  rw [canonicalCocycle_coeff_of_mem S hz]
  set τ := transition S.chart i j
  have hzt : z ∈ (S.chart i).target := hz.1
  have hτt : τ z ∈ (S.chart j).target := transition_mem_target hz
  have hL : ContinuousAt (η.regCoeff i) z := (η.analyticAt_regCoeff h0 i hzt).continuousAt
  have hR : ContinuousAt (fun w => deriv τ w * η.regCoeff j (τ w)) z :=
    ((analyticAt_deriv_transition i j hz).mul
      ((η.analyticAt_regCoeff h0 j hτt).comp (analyticAt_transition i j hz))).continuousAt
  have heq : (η.regCoeff i) =ᶠ[𝓝[≠] z] (fun w => deriv τ w * η.regCoeff j (τ w)) := by
    filter_upwards [eventually_symm_notMem η.poles i hzt,
      nhdsWithin_le_nhds (τ.open_source.mem_nhds hz)] with w hwP hwτ
    have hwt : w ∈ (S.chart i).target := hwτ.1
    have hwP' : (S.chart j).symm (τ w) ∉ η.poles := by rwa [symm_transition hwτ]
    rw [η.regCoeff_eq hwt hwP, η.regCoeff_eq (transition_mem_target hwτ) hwP',
      η.holOn.cocycle i j w hwτ hwP]
  exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)

/-! ### Linear operations -/

open scoped Classical in
/-- The principal residue (zero off the poles). -/
def pres (η : MeroDiff S) (p : M) : ℂ := if p ∈ η.poles then η.res p else 0

open scoped Classical in
/-- The principal double-pole coefficient (zero off the poles). -/
def pdbl (η : MeroDiff S) (p : M) : ℂ := if p ∈ η.poles then η.dbl p else 0

/-- The principal expansion holds at every point with `pres`, `pdbl` (at a non-pole the
coefficient itself is analytic). -/
theorem principal' (η : MeroDiff S) (p : M) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (ctr S p) ∧
      ∀ᶠ z in 𝓝[≠] (ctr S p), η.coeff (atlasChartIdx S p) z =
        η.pdbl p * ((z - ctr S p) ^ 2)⁻¹ + η.pres p * (z - ctr S p)⁻¹ + G z := by
  classical
  by_cases hp : p ∈ η.poles
  · simp only [pdbl, pres, if_pos hp]
    exact η.principal p hp
  · simp only [pdbl, pres, if_neg hp, zero_mul, zero_add]
    refine ⟨η.coeff (atlasChartIdx S p), ?_, EventuallyEq.rfl⟩
    refine η.holOn.analytic _ _ ((S.chart _).map_source (mem_atlasChartIdx S p)) ?_
    rwa [(S.chart _).left_inv (mem_atlasChartIdx S p)]

open scoped Classical in
/-- The difference of two meromorphic differentials. -/
def sub (η₁ η₂ : MeroDiff S) : MeroDiff S where
  coeff i z := η₁.coeff i z - η₂.coeff i z
  poles := η₁.poles ∪ η₂.poles
  holOn := by
    refine ⟨fun i z hz hw => ?_, fun i j z hz hw => ?_⟩
    · have hw' : (S.chart i).symm z ∉ η₁.poles ∧ (S.chart i).symm z ∉ η₂.poles := by
        simpa [not_or] using hw
      exact (η₁.holOn.analytic i z hz hw'.1).sub (η₂.holOn.analytic i z hz hw'.2)
    · have hw' : (S.chart i).symm z ∉ η₁.poles ∧ (S.chart i).symm z ∉ η₂.poles := by
        simpa [not_or] using hw
      rw [η₁.holOn.cocycle i j z hz hw'.1, η₂.holOn.cocycle i j z hz hw'.2]
      ring
  res p := η₁.pres p - η₂.pres p
  dbl p := η₁.pdbl p - η₂.pdbl p
  principal p _ := by
    obtain ⟨G₁, hG₁, h₁⟩ := η₁.principal' p
    obtain ⟨G₂, hG₂, h₂⟩ := η₂.principal' p
    refine ⟨fun z => G₁ z - G₂ z, hG₁.sub hG₂, ?_⟩
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    rw [hz₁, hz₂]
    ring

/-- Adding a holomorphic form. -/
def addHol (η : MeroDiff S) (f : holForms S) : MeroDiff S where
  coeff i z := η.coeff i z + f.1 i z
  poles := η.poles
  holOn := by
    refine ⟨fun i z hz hw => (η.holOn.analytic i z hz hw).add
      ((f.2.1 i).analyticAt ((S.chart i).open_target.mem_nhds hz)), fun i j z hz hw => ?_⟩
    rw [η.holOn.cocycle i j z hz hw, (holOn_holForm f).cocycle i j z hz trivial]
    ring
  res := η.res
  dbl := η.dbl
  principal p hp := by
    obtain ⟨G, hG, h⟩ := η.principal p hp
    refine ⟨fun z => G z + f.1 (atlasChartIdx S p) z, hG.add ?_, ?_⟩
    · exact (f.2.1 _).analyticAt ((S.chart _).open_target.mem_nhds
        ((S.chart _).map_source (mem_atlasChartIdx S p)))
    · filter_upwards [h] with z hz
      rw [hz]
      ring

open scoped Classical in
@[simp] theorem sub_poles (η₁ η₂ : MeroDiff S) : (η₁.sub η₂).poles = η₁.poles ∪ η₂.poles := rfl

@[simp] theorem addHol_poles (η : MeroDiff S) (f : holForms S) :
    (η.addHol f).poles = η.poles := rfl

/-! ### Chain integrals -/

theorem intervalIntegrable_segment (η : MeroDiff S) {n : ℕ} {C : ChartChain S n}
    (hC : η.AvoidsPoles C) (k : Fin (n + 1)) :
    IntervalIntegrable (fun t => deriv (C.curve k) t * η.coeff (C.index k) (C.curve k t))
      volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  refine ((C.smooth k).continuous_deriv le_rfl).continuousOn.mul ?_
  intro t ht
  have hmem : C.curve k t ∈ (S.chart (C.index k)).target :=
    C.mem k (by rwa [uIcc_of_le zero_le_one])
  exact ((η.holOn.analytic _ _ hmem (hC k t ht)).continuousAt.comp
    (C.smooth k).continuous.continuousAt).continuousWithinAt

theorem intervalIntegrable_segment_hol (f : holForms S) {n : ℕ} (C : ChartChain S n)
    (k : Fin (n + 1)) :
    IntervalIntegrable (fun t => deriv (C.curve k) t * f.1 (C.index k) (C.curve k t))
      volume 0 1 :=
  (ofHolForm f).intervalIntegrable_segment (C := C) (fun _ _ _ h => Finset.notMem_empty _ h) k

theorem chainIntegral_sub (η₁ η₂ : MeroDiff S) {n : ℕ} {C : ChartChain S n}
    (h₁ : η₁.AvoidsPoles C) (h₂ : η₂.AvoidsPoles C) :
    (η₁.sub η₂).chainIntegral C = η₁.chainIntegral C - η₂.chainIntegral C := by
  unfold chainIntegral
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← intervalIntegral.integral_sub (η₁.intervalIntegrable_segment h₁ k)
    (η₂.intervalIntegrable_segment h₂ k)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change deriv (C.curve k) t * (η₁.coeff _ _ - η₂.coeff _ _) = _
  ring

theorem chainIntegral_addHol (η : MeroDiff S) (f : holForms S) {n : ℕ} {C : ChartChain S n}
    (h : η.AvoidsPoles C) :
    (η.addHol f).chainIntegral C = η.chainIntegral C + chartChainIntegral S C f := by
  rw [← chainIntegral_ofHolForm]
  unfold chainIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := intervalIntegral.integral_add (η.intervalIntegrable_segment h k)
    (intervalIntegrable_segment_hol f C k)
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans this
  change deriv (C.curve k) t * (η.coeff _ _ + f.1 _ _) = _
  ring

/-- Along a chain avoiding the poles, the chain integral only sees the coefficients off the poles. -/
theorem chainIntegral_eq_of_eqOn (η : MeroDiff S) (H : holForms S) {n : ℕ} {C : ChartChain S n}
    (hC : η.AvoidsPoles C)
    (hH : ∀ i, ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ η.poles → H.1 i z = η.coeff i z) :
    η.chainIntegral C = chartChainIntegral S C H := by
  rw [← chainIntegral_ofHolForm]
  unfold chainIntegral
  refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun t ht => ?_
  have hmem : C.curve k t ∈ (S.chart (C.index k)).target := C.mem k ht
  rw [uIcc_of_le zero_le_one] at ht
  change _ = deriv (C.curve k) t * H.1 _ _
  rw [hH _ _ hmem (hC k t ht)]

end MeroDiff

end ArithCoh.Theta.Reciprocity
