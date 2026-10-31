module

public import RequestProject.Theta.Surface.Stokes
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The `L²` space of 1-forms on a surface (T5 sub-plan, step H1)

A real 1-form `α = u dx + v dy` in a chart is encoded by the complex function `f = u − i v`, so that
`α = Re(f dz)`. Under a holomorphic change of chart `τ` the pull-back is `Re((f∘τ) τ' dz)`: real
1-forms transform with the same cocycle `τ'` as holomorphic 1-forms. The Hodge star is `f ↦ −i f`,
and `|α|² = |f|²`. In these coordinates:

* `L2Ambient S = ⨁ᵢ L²(targetᵢ)` (an `ℓ²` product of Lebesgue `L²` spaces of the chart targets);
* `L2Cocycle S a`: `aᵢ = τ' · aⱼ∘τ` almost everywhere on every overlap;
* `L2Forms S`: the submodule of `L2Ambient S` of cocycle tuples, i.e. the measurable `L²` 1-forms
  on `M` (the `L²` norm of a 1-form is conformally invariant, so every chart component of a global
  `L²` form is `L²` on the whole target);
* `ae_comp_transition`: null sets pull back along chart transitions (images of null sets under the
  differentiable inverse transition are null);
* **`isClosed_L2Forms`** and **`L2Forms.completeSpace`**: the cocycle condition passes to `L²`
  limits (along an a.e. convergent subsequence), so `L2Forms S` is a complex Hilbert space;
* `dCoeff F = ∂ₓF − i ∂ᵧF` (the form `dF`), `dCoeff_chart_change` (`df` satisfies the cocycle).
-/

@[expose] public noncomputable section

open Set Topology Complex MeasureTheory Filter
open scoped ComplexConjugate ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- The finite chart index type of a `FiniteHolAtlas`, as a scoped instance. -/
scoped instance atlasFintype : Fintype S.ι := S.fintype

/-- `L²` of a chart target, for Lebesgue measure. -/
abbrev ChartL2 (i : S.ι) := Lp ℂ 2 (volume.restrict (S.chart i).target)

/-- The ambient Hilbert space `⨁ᵢ L²(targetᵢ)`. -/
abbrev L2Ambient := PiLp 2 (fun i : S.ι => ChartL2 S i)

/-- The cocycle relation `aᵢ = τ' · aⱼ∘τ`, almost everywhere on each overlap. -/
def L2Cocycle (a : S.ι → ℂ → ℂ) : Prop :=
  ∀ i j, ∀ᵐ z ∂(volume.restrict (transition S.chart i j).source),
    a i z = deriv (transition S.chart i j) z * a j (transition S.chart i j z)

theorem transition_symm_differentiableOn (i j : S.ι) :
    DifferentiableOn ℝ (transition S.chart i j).symm (transition S.chart i j).target := by
  have h : DifferentiableOn ℂ (transition S.chart j i) (transition S.chart j i).source :=
    (groupoid_contDiff (S.holo j i)).differentiableOn (by simp)
  exact h.restrictScalars ℝ

/-- Almost-everywhere statements on a target restrict to an overlap. -/
theorem ae_transition_source (i j : S.ι) {P : ℂ → Prop}
    (h : ∀ᵐ z ∂(volume.restrict (S.chart i).target), P z) :
    ∀ᵐ z ∂(volume.restrict (transition S.chart i j).source), P z :=
  ae_restrict_of_ae_restrict_of_subset (fun _ hz => hz.1) h

/-- **Null sets pull back along chart transitions.** -/
theorem ae_comp_transition (i j : S.ι) {P : ℂ → Prop}
    (h : ∀ᵐ w ∂(volume.restrict (S.chart j).target), P w) :
    ∀ᵐ z ∂(volume.restrict (transition S.chart i j).source), P (transition S.chart i j z) := by
  set τ := transition S.chart i j
  rw [ae_restrict_iff' (S.chart j).open_target.measurableSet, ae_iff] at h
  rw [ae_restrict_iff' τ.open_source.measurableSet, ae_iff]
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume ((transition_symm_differentiableOn S i j).mono inter_subset_left)
    (measure_mono_null inter_subset_right h))
  intro z hz
  simp only [mem_setOf_eq, Classical.not_imp] at hz
  exact ⟨τ z, ⟨τ.map_source hz.1, fun h' => hz.2 (h' (τ.map_source hz.1).1)⟩, τ.left_inv hz.1⟩

/-- **The space of `L²` 1-forms on `M`**: cocycle tuples in `⨁ᵢ L²(targetᵢ)`. -/
def L2Forms : Submodule ℂ (L2Ambient S) where
  carrier := {a | L2Cocycle S fun i => (a i : ℂ → ℂ)}
  zero_mem' := by
    intro i j
    filter_upwards [ae_transition_source S i j (Lp.coeFn_zero ℂ 2 _),
      ae_comp_transition S i j (Lp.coeFn_zero ℂ 2 _)] with z h1 h2
    simp only [PiLp.zero_apply]
    rw [h1, h2]
    simp
  add_mem' := by
    intro a b ha hb i j
    filter_upwards [ae_transition_source S i j (Lp.coeFn_add (a i) (b i)),
      ae_comp_transition S i j (Lp.coeFn_add (a j) (b j)), ha i j, hb i j] with z h1 h2 h3 h4
    simp only [PiLp.add_apply]
    rw [h1, h2]
    simp only [Pi.add_apply]
    rw [h3, h4]
    ring
  smul_mem' := by
    intro c a ha i j
    filter_upwards [ae_transition_source S i j (Lp.coeFn_smul c (a i)),
      ae_comp_transition S i j (Lp.coeFn_smul c (a j)), ha i j] with z h1 h2 h3
    simp only [PiLp.smul_apply]
    rw [h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h3]
    ring

theorem mem_L2Forms (a : L2Ambient S) : a ∈ L2Forms S ↔ L2Cocycle S fun i => (a i : ℂ → ℂ) :=
  Iff.rfl

/-- **`L2Forms S` is closed**: the cocycle relation passes to `L²` limits. -/
theorem isClosed_L2Forms : IsClosed (L2Forms S : Set (L2Ambient S)) := by
  have hC : (L2Forms S : Set (L2Ambient S)) = ⋂ i, ⋂ j, {a : L2Ambient S |
      ∀ᵐ z ∂(volume.restrict (transition S.chart i j).source), (a i : ℂ → ℂ) z =
        deriv (transition S.chart i j) z * (a j : ℂ → ℂ) (transition S.chart i j z)} := by
    ext a
    simp only [SetLike.mem_coe, mem_L2Forms, L2Cocycle, mem_iInter, mem_setOf_eq]
  rw [hC]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  refine IsSeqClosed.isClosed fun a b ha hab => ?_
  have hi : Tendsto (fun n => a n i) atTop (𝓝 (b i)) :=
    ((PiLp.continuous_apply 2 _ i).tendsto b).comp hab
  have hj : Tendsto (fun n => a n j) atTop (𝓝 (b j)) :=
    ((PiLp.continuous_apply 2 _ j).tendsto b).comp hab
  obtain ⟨n₁, hn₁, h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hi).exists_seq_tendsto_ae
  have hj' : Tendsto (fun n => a (n₁ n) j) atTop (𝓝 (b j)) := hj.comp hn₁.tendsto_atTop
  obtain ⟨n₂, hn₂, h₂⟩ := (tendstoInMeasure_of_tendsto_Lp hj').exists_seq_tendsto_ae
  have h₁' := ae_transition_source S i j (h₁.mono fun z hz => hz.comp hn₂.tendsto_atTop)
  have h₂' := ae_comp_transition S i j h₂
  have hall : ∀ᵐ z ∂(volume.restrict (transition S.chart i j).source), ∀ n,
      (a (n₁ (n₂ n)) i : ℂ → ℂ) z = deriv (transition S.chart i j) z *
        (a (n₁ (n₂ n)) j : ℂ → ℂ) (transition S.chart i j z) :=
    ae_all_iff.2 fun n => ha (n₁ (n₂ n))
  filter_upwards [h₁', h₂', hall] with z hz1 hz2 hz3
  have e : ((fun n => (a (n₁ n) i : ℂ → ℂ) z) ∘ n₂) = fun n => deriv (transition S.chart i j) z *
      (a (n₁ (n₂ n)) j : ℂ → ℂ) (transition S.chart i j z) := funext fun n => hz3 n
  rw [e] at hz1
  exact tendsto_nhds_unique hz1 (hz2.const_mul _)

/-- **Completeness (H1)**: `L2Forms S` is a complex Hilbert space. -/
instance L2Forms.completeSpace : CompleteSpace (L2Forms S) :=
  (isClosed_L2Forms S).completeSpace_coe

/-! ### Continuous cocycle forms are `L²` (conformal invariance) -/

variable {S}

/-- Integrability of a 2-form density moves from chart `j` to chart `i`. -/
theorem integrableOn_density_change (h : S.ι → ℂ → ℝ) (i j : S.ι)
    (hcoc : ∀ z ∈ (transition S.chart i j).source,
      h i z = normSq (deriv (transition S.chart i j) z) * h j (transition S.chart i j z))
    (hi : ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ (S.chart j).source → h i z = 0)
    (hint : IntegrableOn (h j) (S.chart j).target) : IntegrableOn (h i) (S.chart i).target := by
  set τ := transition S.chart i j
  have hderiv : ∀ z ∈ τ.source, HasFDerivWithinAt τ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv τ z)).restrictScalars ℝ) τ.source z :=
    fun z hz => ((transition_hasDerivAt S.chart S.holo i j hz).hasFDerivAt.restrictScalars ℝ
      |>.hasFDerivWithinAt)
  have h1 : IntegrableOn (h j) (τ '' τ.source) := by
    rw [τ.image_source_eq_target]
    exact hint.mono_set fun w hw => hw.1
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume τ.open_source.measurableSet
    hderiv τ.injOn] at h1
  have h2 : IntegrableOn (h i) τ.source := h1.congr_fun (fun z hz => by
    rw [det_restrictScalars_toSpanSingleton, abs_of_nonneg (Complex.normSq_nonneg _),
      smul_eq_mul, hcoc z hz]) τ.open_source.measurableSet
  exact h2.of_forall_diff_eq_zero (S.chart i).open_target.measurableSet
    fun z hz => hi z hz.1 fun h' => hz.2 ⟨hz.1, h'⟩

/-- **Continuous cocycle 1-forms are `L²` on every chart target** (the `L²` norm of a 1-form is
conformally invariant, and a partition of unity reduces to compact pieces). -/
theorem memLp_chart_of_cocycle [CompactSpace M] [T2Space M] {a : S.ι → ℂ → ℂ}
    (hc : ∀ i, ContinuousOn (a i) (S.chart i).target)
    (hcoc : ∀ i j, ∀ z ∈ (transition S.chart i j).source,
      a i z = deriv (transition S.chart i j) z * a j (transition S.chart i j z)) (i : S.ι) :
    MemLp (a i) 2 (volume.restrict (S.chart i).target) := by
  obtain ⟨P⟩ := exists_chartPartition S
  set ρ := P.toPartitionOfUnity
  have hρ : ∀ p, ∑ j, ρ j p = 1 := fun p => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ p)
  rw [memLp_two_iff_integrable_sq_norm ((hc i).aestronglyMeasurable
    (S.chart i).open_target.measurableSet)]
  have hsum : (fun z => ‖a i z‖ ^ 2) = fun z => ∑ j, ρ j ((S.chart i).symm z) * ‖a i z‖ ^ 2 := by
    funext z
    rw [← Finset.sum_mul, hρ, one_mul]
  rw [hsum]
  refine integrable_finset_sum _ fun j _ => ?_
  refine integrableOn_density_change (fun k z => ρ j ((S.chart k).symm z) * ‖a k z‖ ^ 2) i j
    (fun z hz => ?_) (fun z _ hz => ?_) ?_
  · have hp : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
      (S.chart j).left_inv hz.2
    simp only
    rw [hcoc i j z hz, hp, norm_mul, Complex.normSq_eq_norm_sq]
    ring
  · simp only
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (P.subordinate j h), zero_mul]
  · refine integrableOn_target_of_vanish j (((ρ j).continuous.comp_continuousOn
      (S.chart j).continuousOn_symm).mul ((hc j).norm.pow 2)) (isClosed_tsupport _).isCompact
      (P.subordinate j) fun z _ hz => ?_
    simp only
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-! ### Holomorphic forms are `L²` forms -/

theorem memLp_holForm [CompactSpace M] [T2Space M] (f : holForms S) (i : S.ι) :
    MemLp (f.1 i) 2 (volume.restrict (S.chart i).target) :=
  memLp_chart_of_cocycle (fun i => (f.2.1 i).continuousOn) (fun i j z hz => by
    rw [f.2.2.2 i j z hz, canonicalCocycle_coeff_of_mem S hz]) i

/-- A cocycle tuple of `L²` functions defines an element of `L2Forms S`. -/
def L2Forms.mk' {a : S.ι → ℂ → ℂ} (ha : ∀ i, MemLp (a i) 2 (volume.restrict (S.chart i).target))
    (hcoc : ∀ i j, ∀ z ∈ (transition S.chart i j).source,
      a i z = deriv (transition S.chart i j) z * a j (transition S.chart i j z)) :
    L2Forms S :=
  ⟨WithLp.toLp 2 fun i => (ha i).toLp (a i), fun i j => by
    filter_upwards [ae_transition_source S i j (ha i).coeFn_toLp,
      ae_comp_transition S i j (ha j).coeFn_toLp,
      ae_restrict_mem (transition S.chart i j).open_source.measurableSet] with z h1 h2 hz
    change ((ha i).toLp (a i) : ℂ → ℂ) z = deriv (transition S.chart i j) z *
      ((ha j).toLp (a j) : ℂ → ℂ) (transition S.chart i j z)
    rw [h1, h2, hcoc i j z hz]⟩

theorem L2Forms.mk'_apply_ae {a : S.ι → ℂ → ℂ}
    (ha : ∀ i, MemLp (a i) 2 (volume.restrict (S.chart i).target))
    (hcoc : ∀ i j, ∀ z ∈ (transition S.chart i j).source,
      a i z = deriv (transition S.chart i j) z * a j (transition S.chart i j z)) (i : S.ι) :
    ((L2Forms.mk' ha hcoc : L2Ambient S) i : ℂ → ℂ) =ᵐ[volume.restrict (S.chart i).target] a i :=
  (ha i).coeFn_toLp

/-- The `L²` class of a holomorphic 1-form. -/
def holToL2 [CompactSpace M] [T2Space M] (f : holForms S) : L2Forms S :=
  L2Forms.mk' (memLp_holForm f) fun i j z hz => by
    rw [f.2.2.2 i j z hz, canonicalCocycle_coeff_of_mem S hz]

/-! ### Exact forms `df`, the star `⋆ = −i`, and `⟨df, ⋆dg⟩ = 0` -/

/-- The `dz`-coefficient of `dF`: `∂ₓF − i ∂ᵧF`, so that `dF = Re((∂ₓF − i ∂ᵧF) dz)`. -/
def dCoeff (F : ℂ → ℝ) (z : ℂ) : ℂ := (dirDeriv F 1 z : ℂ) - I * (dirDeriv F I z : ℂ)

theorem dCoeff_comp_holo {F : ℂ → ℝ} {τ : ℂ → ℂ} {a z : ℂ} (hτ : HasDerivAt τ a z)
    (hF : DifferentiableAt ℝ F (τ z)) : dCoeff (F ∘ τ) z = a * dCoeff F (τ z) := by
  unfold dCoeff dirDeriv
  rw [fderiv_comp_holo hτ hF, fderiv_comp_holo hτ hF]
  have h1 : a * 1 = a.re • (1 : ℂ) + a.im • I := by
    apply Complex.ext <;> simp
  have h2 : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext <;> simp
  rw [h1, h2]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp

theorem dCoeff_chart_change {f : M → ℝ} (hf : ChartSmooth S f) (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    dCoeff (f ∘ (S.chart i).symm) z =
      deriv (transition S.chart i j) z * dCoeff (f ∘ (S.chart j).symm) (transition S.chart i j z) := by
  have hτz : transition S.chart i j z ∈ (S.chart j).target :=
    ((transition S.chart i j).map_source hz).1
  have he := comp_symm_eventuallyEq_transition f i j hz
  have hd : dCoeff (f ∘ (S.chart i).symm) z =
      dCoeff ((f ∘ (S.chart j).symm) ∘ transition S.chart i j) z := by
    unfold dCoeff dirDeriv
    rw [he.fderiv_eq]
  rw [hd]
  exact dCoeff_comp_holo (transition_hasDerivAt S.chart S.holo i j hz) (hf.differentiableAt hτz)

theorem continuousOn_dCoeff {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContinuousOn (dCoeff F) U := by
  have hd : ∀ v, ContinuousOn (dirDeriv F v) U :=
    fun v => (hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  exact (continuous_ofReal.comp_continuousOn (hd 1)).sub
    (continuousOn_const.mul (continuous_ofReal.comp_continuousOn (hd I)))

/-- The `L²` class of the exact form `df` of a smooth function on a compact surface. -/
def exactForm [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : ChartSmooth S f) : L2Forms S :=
  L2Forms.mk' (a := fun i => dCoeff (f ∘ (S.chart i).symm))
    (memLp_chart_of_cocycle (fun i => continuousOn_dCoeff (S.chart i).open_target (hf i))
      (fun i j z hz => dCoeff_chart_change hf i j hz))
    (fun i j z hz => dCoeff_chart_change hf i j hz)

theorem exactForm_apply_ae [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : ChartSmooth S f)
    (i : S.ι) : (((exactForm hf : L2Forms S) : L2Ambient S) i : ℂ → ℂ)
      =ᵐ[volume.restrict (S.chart i).target] dCoeff (f ∘ (S.chart i).symm) :=
  L2Forms.mk'_apply_ae _ _ i

variable (S)

/-- `E`: the closure of the exact forms `df`, `f` smooth (a real subspace). -/
def exactL2 [CompactSpace M] [T2Space M] : Submodule ℝ (L2Forms S) :=
  (Submodule.span ℝ {a | ∃ (f : M → ℝ) (hf : ChartSmooth S f), a = exactForm hf}).topologicalClosure

/-- `E* = ⋆E`: the closure of the co-exact forms `⋆df = −i df`. -/
def coexactL2 [CompactSpace M] [T2Space M] : Submodule ℝ (L2Forms S) :=
  (Submodule.span ℝ {a | ∃ (f : M → ℝ) (hf : ChartSmooth S f),
    a = (-I) • exactForm hf}).topologicalClosure

/-- The intrinsic (complex) pairing `⟨a, b⟩ = Σᵢ ∫_{targetᵢ} ρᵢ aᵢ conj bᵢ` of `L²` 1-forms; its
real part is the real `L²` inner product `∫_M α ∧ ⋆β`. -/
def l2Inner (P : ChartPartition S) (a b : L2Forms S) : ℂ :=
  ∑ i, ∫ z in (S.chart i).target, ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
    ((a : L2Ambient S) i : ℂ → ℂ) z * conj (((b : L2Ambient S) i : ℂ → ℂ) z)

variable {S}

theorem re_dCoeff_mul_conj_star (F G : ℂ → ℝ) (z : ℂ) :
    (dCoeff F z * conj (-I * dCoeff G z)).re = -jac F G z := by
  simp only [dCoeff, jac, map_mul, map_neg, conj_I, map_sub, conj_ofReal]
  simp only [mul_re, sub_re, ofReal_re, mul_im, I_re, I_im, ofReal_im, sub_im, neg_re, neg_im]
  ring

/-- **`E ⊥ E*` on generators (H2)**: `⟨df, ⋆dg⟩ = −∫_M df ∧ dg = 0` for smooth `f, g`. -/
theorem re_l2Inner_exactForm_star [CompactSpace M] [T2Space M] (P : SmoothChartPartition S)
    {f g : M → ℝ} (hf : ChartSmooth S f) (hg : ChartSmooth S g) :
    (l2Inner S P.toChartPartition (exactForm hf) ((-I) • exactForm hg)).re = 0 := by
  set ρ := P.toPartitionOfUnity
  have hterm : ∀ i, (∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
      (((exactForm hf : L2Forms S) : L2Ambient S) i : ℂ → ℂ) z *
      conj (((((-I) • exactForm hg : L2Forms S) : L2Ambient S) i : ℂ → ℂ) z)).re =
      -∫ z in (S.chart i).target, ρ i ((S.chart i).symm z) *
        jac (f ∘ (S.chart i).symm) (g ∘ (S.chart i).symm) z := by
    intro i
    have hae : ∀ᵐ z ∂(volume.restrict (S.chart i).target),
        ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
          (((exactForm hf : L2Forms S) : L2Ambient S) i : ℂ → ℂ) z *
          conj (((((-I) • exactForm hg : L2Forms S) : L2Ambient S) i : ℂ → ℂ) z) =
        ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) * (dCoeff (f ∘ (S.chart i).symm) z *
          conj (-I * dCoeff (g ∘ (S.chart i).symm) z)) := by
      have h1 := exactForm_apply_ae hf i
      have h2 := exactForm_apply_ae hg i
      have h3 := Lp.coeFn_smul (-I) (((exactForm hg : L2Forms S) : L2Ambient S) i)
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      change _ * _ * conj ((((-I) • ((exactForm hg : L2Forms S) : L2Ambient S)) i : ℂ → ℂ) z) = _
      rw [PiLp.smul_apply, hz3, Pi.smul_apply, smul_eq_mul]
      rw [hz1, hz2, mul_assoc]
    have hint : IntegrableOn (fun z => ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
        (dCoeff (f ∘ (S.chart i).symm) z * conj (-I * dCoeff (g ∘ (S.chart i).symm) z)))
        (S.chart i).target := by
      have hc : ContinuousOn (fun z => ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
          (dCoeff (f ∘ (S.chart i).symm) z * conj (-I * dCoeff (g ∘ (S.chart i).symm) z)))
          (S.chart i).target :=
        (continuous_ofReal.comp_continuousOn ((ρ i).continuous.comp_continuousOn
          (S.chart i).continuousOn_symm)).mul
          ((continuousOn_dCoeff (S.chart i).open_target (hf i)).mul (continuous_conj.comp_continuousOn
            (continuousOn_const.mul (continuousOn_dCoeff (S.chart i).open_target (hg i)))))
      refine ((hc.mono (t := (S.chart i) '' tsupport (ρ i)) ?_).integrableOn_compact ?_).of_forall_diff_eq_zero
        (S.chart i).open_target.measurableSet ?_
      · exact image_subset_iff.2 fun p hp => (S.chart i).map_source (P.subordinate i hp)
      · exact (isClosed_tsupport _).isCompact.image_of_continuousOn
          ((S.chart i).continuousOn.mono (P.subordinate i))
      · intro z hz
        have hnot : (S.chart i).symm z ∉ tsupport (ρ i) := fun h =>
          hz.2 ⟨_, h, (S.chart i).right_inv hz.1⟩
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hre := integral_re hint
    simp only [RCLike.re_to_complex] at hre
    rw [integral_congr_ae hae, ← hre, ← integral_neg]
    refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z _ => ?_
    simp only
    rw [re_ofReal_mul, re_dCoeff_mul_conj_star]
    ring
  have hw := wedgeIntegral_eq_zero S P hf hg
  unfold wedgeIntegral at hw
  unfold l2Inner
  rw [re_sum, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_neg_distrib, neg_eq_zero]
  exact hw

end ArithCoh.Theta
