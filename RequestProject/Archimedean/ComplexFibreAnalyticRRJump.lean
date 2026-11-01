module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRCanonical

/-!
# The jump bound `h⁰(E + p) ≤ h⁰(E) + 1`

`complexFibreRRLeading E p : L(E + p) → ℂ` reads off the coefficient of order `-(E(p) + 1)`
at `p` (in the chart `complexFibreRRChartAt p`); its kernel consists of the functions of order
`≥ -E(p)` there (`complexFibreRRLeading_ker_iff`), and these restrict injectively into `L(E)`.

* `complexFibreAnalyticL_jump_le`: `h⁰(E + p) ≤ h⁰(E) + 1`;
* `complexFibreAnalyticL_jump_exists`: if `h⁰(E) < h⁰(E + p)`, some `f ∈ L(E + p)` has order
  `< -E(p)` at `p`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance analyticRRJumpPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

theorem complexFibreRR_order_sub_zpow (z₀ : ℂ) (m : ℤ) :
    meromorphicOrderAt (fun w : ℂ => (w - z₀) ^ m) z₀ = (m : WithTop ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (by fun_prop)]
  exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w => by simp⟩

/-- Orders of functions in `L(E)` do not depend on the chart. -/
theorem complexFibreRRL_order_chart {E : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E) {i j : I} {q : ComplexRationalPoint C σ}
    (hi : q ∈ (φ i).source) (hj : q ∈ (φ j).source) :
    meromorphicOrderAt (f.val j) ((φ j) q) = meromorphicOrderAt (f.val i) ((φ i) q) := by
  have hzT : (φ j) q ∈ ((φ j).symm.trans (φ i)).source := by
    refine ⟨(φ j).map_source hj, ?_⟩
    change (φ j).symm ((φ j) q) ∈ (φ i).source
    rw [(φ j).left_inv hj]
    exact hi
  have htr := complexFibreRR_order_transfer (Fi := f.val i) (Fj := f.val j) (A := fun _ => 1) hzT
    analyticAt_const one_ne_zero (fun w hw => by rw [one_mul]; exact f.property.2.2.1 j i w hw)
  have hT : ((φ j).symm.trans (φ i)) ((φ j) q) = (φ i) q := by
    change (φ i) ((φ j).symm ((φ j) q)) = _
    rw [(φ j).left_inv hj]
  rw [htr.1, hT]

variable (E : ComplexFibreAnalyticDivisor C σ) (p : ComplexRationalPoint C σ)

/-- The centre of the chart at `p`. -/
abbrev complexFibreRRCentreAt : ℂ := (φ (complexFibreRRChartAt (hSmooth := hSmooth) p)) p

theorem complexFibreRR_add_single_apply :
    (E + Finsupp.single p (1 : ℤ)) p = E p + 1 := by simp

theorem complexFibreRR_leading_tendsto
    (f : complexFibreAnalyticLSubmodule C σ hSmooth (E + Finsupp.single p 1)) :
    MeromorphicAt (fun w => (w - complexFibreRRCentreAt (hSmooth := hSmooth) p) ^ (E p + 1) *
        f.val (complexFibreRRChartAt (hSmooth := hSmooth) p) w)
      (complexFibreRRCentreAt (hSmooth := hSmooth) p) ∧
    0 ≤ meromorphicOrderAt (fun w => (w - complexFibreRRCentreAt (hSmooth := hSmooth) p) ^
        (E p + 1) * f.val (complexFibreRRChartAt (hSmooth := hSmooth) p) w)
      (complexFibreRRCentreAt (hSmooth := hSmooth) p) := by
  have hmem := complexFibreRRChartAt_mem (hSmooth := hSmooth) p
  have hz := (φ (complexFibreRRChartAt (hSmooth := hSmooth) p)).map_source hmem
  have hm := complexFibreRRL_meromorphicAt f hz
  have ho := complexFibreRRL_order_ge f hz
  rw [(φ _).left_inv hmem, complexFibreRR_add_single_apply] at ho
  have hpm : MeromorphicAt (fun w : ℂ => (w - complexFibreRRCentreAt (hSmooth := hSmooth) p) ^
      (E p + 1)) (complexFibreRRCentreAt (hSmooth := hSmooth) p) := by fun_prop
  refine ⟨hpm.mul hm, ?_⟩
  change 0 ≤ meromorphicOrderAt ((fun w : ℂ => (w - complexFibreRRCentreAt (hSmooth := hSmooth) p) ^
    (E p + 1)) * f.val _) _
  rw [meromorphicOrderAt_mul hpm hm, complexFibreRR_order_sub_zpow]
  calc (0 : WithTop ℤ) = ((E p + 1 : ℤ) : WithTop ℤ) + ((-(E p + 1) : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add, show (E p + 1 : ℤ) + -(E p + 1) = 0 by ring]; rfl
    _ ≤ _ := add_le_add_right ho _

/-- **The leading coefficient at `p`.** -/
def complexFibreRRLeading :
    complexFibreAnalyticLSubmodule C σ hSmooth (E + Finsupp.single p 1) →ₗ[ℂ] ℂ where
  toFun f := limUnder (𝓝[≠] complexFibreRRCentreAt (hSmooth := hSmooth) p)
    (fun w => (w - complexFibreRRCentreAt (hSmooth := hSmooth) p) ^ (E p + 1) *
      f.val (complexFibreRRChartAt (hSmooth := hSmooth) p) w)
  map_add' f g := by
    obtain ⟨a, ha⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
      (complexFibreRR_leading_tendsto E p f).1 (complexFibreRR_leading_tendsto E p f).2
    obtain ⟨b, hb⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
      (complexFibreRR_leading_tendsto E p g).1 (complexFibreRR_leading_tendsto E p g).2
    rw [ha.limUnder_eq, hb.limUnder_eq]
    refine ((ha.add hb).congr fun w => ?_).limUnder_eq
    change _ + _ = _ * (f.val _ w + g.val _ w)
    ring
  map_smul' c f := by
    obtain ⟨a, ha⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
      (complexFibreRR_leading_tendsto E p f).1 (complexFibreRR_leading_tendsto E p f).2
    rw [ha.limUnder_eq, RingHom.id_apply, smul_eq_mul]
    refine ((ha.const_mul c).congr fun w => ?_).limUnder_eq
    change c * _ = _ * (c * f.val _ w)
    ring

/-- The kernel of the leading coefficient: order `≥ -E(p)` at `p`. -/
theorem complexFibreRRLeading_ker_iff
    (f : complexFibreAnalyticLSubmodule C σ hSmooth (E + Finsupp.single p 1)) :
    complexFibreRRLeading E p f = 0 ↔ ((-E p : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (f.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
        (complexFibreRRCentreAt (hSmooth := hSmooth) p) := by
  set z := complexFibreRRCentreAt (hSmooth := hSmooth) p
  set F := f.val (complexFibreRRChartAt (hSmooth := hSmooth) p)
  obtain ⟨hgm, hgo⟩ := complexFibreRR_leading_tendsto E p f
  obtain ⟨a, ha⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hgm hgo
  have hFm : MeromorphicAt F z := complexFibreRRL_meromorphicAt f
    ((φ _).map_source (complexFibreRRChartAt_mem (hSmooth := hSmooth) p))
  have hpm : MeromorphicAt (fun w : ℂ => (w - z) ^ (E p + 1)) z := by fun_prop
  have hgord : meromorphicOrderAt (fun w => (w - z) ^ (E p + 1) * F w) z =
      ((E p + 1 : ℤ) : WithTop ℤ) + meromorphicOrderAt F z := by
    change meromorphicOrderAt ((fun w : ℂ => (w - z) ^ (E p + 1)) * F) z = _
    rw [meromorphicOrderAt_mul hpm hFm, complexFibreRR_order_sub_zpow]
  change limUnder _ _ = 0 ↔ _
  rw [ha.limUnder_eq]
  constructor
  · intro ha0
    rw [ha0] at ha
    have hpos : 0 < meromorphicOrderAt (fun w => (w - z) ^ (E p + 1) * F w) z := by
      rcases hgo.eq_or_lt with h | h
      · obtain ⟨c, hc0, hc⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hgm h.symm
        exact absurd (tendsto_nhds_unique ha hc).symm hc0
      · exact h
    rw [hgord] at hpos
    by_cases htop : meromorphicOrderAt F z = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hn, ← WithTop.coe_add] at hpos
      rw [← hn]
      have : 0 < E p + 1 + n := by exact_mod_cast hpos
      exact_mod_cast (by omega : -E p ≤ n)
  · intro ho
    have hpos : 0 < meromorphicOrderAt (fun w => (w - z) ^ (E p + 1) * F w) z := by
      rw [hgord]
      by_cases htop : meromorphicOrderAt F z = ⊤
      · rw [htop]; simp
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
        rw [← hn] at ho ⊢
        rw [← WithTop.coe_add]
        have : -E p ≤ n := by exact_mod_cast ho
        exact_mod_cast (by omega : (0 : ℤ) < E p + 1 + n)
    exact tendsto_nhds_unique ha (tendsto_zero_of_meromorphicOrderAt_pos hpos)

theorem complexFibreRRLeading_ker_order
    (f : complexFibreAnalyticLSubmodule C σ hSmooth (E + Finsupp.single p 1))
    (hf : complexFibreRRLeading E p f = 0) :
    ∀ (i : I) (z : ℂ), z ∈ (φ i).target →
      ((-E ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f.val i) z := by
  intro i z hz
  by_cases hq : (φ i).symm z = p
  · have h := (complexFibreRRLeading_ker_iff E p f).mp hf
    have hc := complexFibreRRL_order_chart f (complexFibreRRChartAt_mem (hSmooth := hSmooth) p)
      (show p ∈ (φ i).source from hq ▸ (φ i).map_target hz)
    rw [hq]
    have hz' : (φ i) p = z := by rw [← hq, (φ i).right_inv hz]
    rw [hz'] at hc
    rw [hc]
    exact h
  · have h := complexFibreRRL_order_ge f hz
    have : (E + Finsupp.single p (1 : ℤ)) ((φ i).symm z) = E ((φ i).symm z) := by
      simp [Finsupp.single_apply, Ne.symm hq]
    rwa [this] at h

/-- The kernel restricts injectively into `L(E)`. -/
def complexFibreRRLeadingKerToL :
    LinearMap.ker (complexFibreRRLeading (hSmooth := hSmooth) E p) →ₗ[ℂ]
      complexFibreAnalyticLSubmodule C σ hSmooth E where
  toFun f := complexFibreRRLRestrict E (E + Finsupp.single p 1) f.val
    (complexFibreRRLeading_ker_order E p f.val f.property)
  map_add' f g := by
    classical
    apply complexFibreRRL_ext (E.support ∪ (E + Finsupp.single p 1).support)
    intro i z hz hS
    rw [complexFibreRRLRestrict_eq _ _ _ _ hz hS]
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [complexFibreRRLRestrict_eq _ _ _ _ hz hS, complexFibreRRLRestrict_eq _ _ _ _ hz hS]
  map_smul' c f := by
    classical
    apply complexFibreRRL_ext (E.support ∪ (E + Finsupp.single p 1).support)
    intro i z hz hS
    rw [complexFibreRRLRestrict_eq _ _ _ _ hz hS]
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    rw [complexFibreRRLRestrict_eq _ _ _ _ hz hS]

theorem complexFibreRRLeadingKerToL_injective :
    Function.Injective (complexFibreRRLeadingKerToL (hSmooth := hSmooth) E p) := by
  classical
  intro f g hfg
  apply Subtype.ext
  apply complexFibreRRL_ext (E.support ∪ (E + Finsupp.single p 1).support)
  intro i z hz hS
  have h := congrFun (congrFun (congrArg Subtype.val hfg) i) z
  have h' : (complexFibreRRLRestrict E (E + Finsupp.single p 1) f.val
      (complexFibreRRLeading_ker_order E p f.val f.property)).val i z =
      (complexFibreRRLRestrict E (E + Finsupp.single p 1) g.val
      (complexFibreRRLeading_ker_order E p g.val g.property)).val i z := h
  rw [complexFibreRRLRestrict_eq _ _ _ _ hz hS, complexFibreRRLRestrict_eq _ _ _ _ hz hS] at h'
  exact h'

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- **`h⁰(E + p) ≤ h⁰(E) + 1`.** -/
theorem complexFibreAnalyticL_jump_le :
    Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth (E + Finsupp.single p 1)) ≤
      Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E) + 1 := by
  haveI := complexFibreAnalyticL_finiteDimensional (hSmooth := hSmooth) E
  haveI := complexFibreAnalyticL_finiteDimensional (hSmooth := hSmooth) (E + Finsupp.single p 1)
  have hrn := LinearMap.finrank_range_add_finrank_ker (complexFibreRRLeading (hSmooth := hSmooth) E p)
  have hr : Module.finrank ℂ (LinearMap.range (complexFibreRRLeading (hSmooth := hSmooth) E p)) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  have hk := LinearMap.finrank_le_finrank_of_injective
    (complexFibreRRLeadingKerToL_injective (hSmooth := hSmooth) E p)
  omega

/-- **A jump is witnessed by a function of larger pole order.** -/
theorem complexFibreAnalyticL_jump_exists
    (h : Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E) <
      Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth (E + Finsupp.single p 1))) :
    ∃ f : complexFibreAnalyticLSubmodule C σ hSmooth (E + Finsupp.single p 1),
      meromorphicOrderAt (f.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
        (complexFibreRRCentreAt (hSmooth := hSmooth) p) < ((-E p : ℤ) : WithTop ℤ) := by
  haveI := complexFibreAnalyticL_finiteDimensional (hSmooth := hSmooth) E
  haveI := complexFibreAnalyticL_finiteDimensional (hSmooth := hSmooth) (E + Finsupp.single p 1)
  by_contra hno
  push_neg at hno
  have hker : LinearMap.ker (complexFibreRRLeading (hSmooth := hSmooth) E p) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    exact (complexFibreRRLeading_ker_iff E p f).mpr (hno f)
  have hk := LinearMap.finrank_le_finrank_of_injective
    (complexFibreRRLeadingKerToL_injective (hSmooth := hSmooth) E p)
  rw [hker, finrank_top] at hk
  omega

end ArithCoh.Archimedean
