module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRMaps

/-!
# A canonical divisor `K = div ω₀` and `h⁰(K − E) = h⁰(Ω(E))`

On a compact connected `X_σ`, for a nonzero holomorphic one-form `ω₀`:

* `complexFibreRRCanonicalDivisor ω₀` (`K`): the vanishing orders of `ω₀`, a finitely
  supported effective divisor; in every chart, `ord_z ω₀ = K(q)` (`complexFibreRR_order_omega₀`).
* `complexFibreRROmegaToL`: `ω ↦ ω/ω₀`, injective `Ω(E) → L(K − E)`;
  `complexFibreRRLToOmega`: `h ↦ h ω₀`, injective `L(K − E) → Ω(E)`.
* `complexFibreAnalyticOmega_finrank_eq`: `dim Ω(E) = h⁰(K − E)` for every divisor `E`.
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
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance analyticRRCanonicalPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Meromorphy and orders in `Ω(E)` -/

theorem complexFibreRROmega_meromorphicAt {E : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticOmegaSubmodule C σ hSmooth E) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) : MeromorphicAt (f.val i) z := by
  by_cases hE : E ((φ i).symm z) = 0
  · exact (f.property.1 i z hz hE).meromorphicAt
  · exact (f.property.2.1 i z hz hE).2.1

theorem complexFibreRROmega_order_ge {E : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticOmegaSubmodule C σ hSmooth E) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) :
    ((E ((φ i).symm z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f.val i) z := by
  by_cases hE : E ((φ i).symm z) = 0
  · rw [hE]
    exact (f.property.1 i z hz hE).meromorphicOrderAt_nonneg
  · exact (f.property.2.1 i z hz hE).2.2

/-! ### The canonical divisor -/

variable [ConnectedSpace (ComplexRationalPoint C σ)] (ω₀ : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)

/-- The chart chosen at a point. -/
def complexFibreRRChartAt (q : ComplexRationalPoint C σ) : I :=
  ((complexFibreCanonicalUnitPartition C σ hSmooth).cover q).choose

omit [ConnectedSpace (ComplexRationalPoint C σ)] in
theorem complexFibreRRChartAt_mem (q : ComplexRationalPoint C σ) :
    q ∈ (φ (complexFibreRRChartAt (hSmooth := hSmooth) q)).source :=
  ((complexFibreCanonicalUnitPartition C σ hSmooth).cover q).choose_spec.2

/-- The vanishing order of `ω₀` at `q`. -/
def complexFibreRROrderOmega₀ (q : ComplexRationalPoint C σ) : WithTop ℤ :=
  meromorphicOrderAt (ω₀.val (complexFibreRRChartAt (hSmooth := hSmooth) q))
    ((φ (complexFibreRRChartAt (hSmooth := hSmooth) q)) q)

omit [ConnectedSpace (ComplexRationalPoint C σ)] in
theorem complexFibreRR_order_omega₀_chart {j : I} {q : ComplexRationalPoint C σ}
    (hj : q ∈ (φ j).source) :
    meromorphicOrderAt (ω₀.val j) ((φ j) q) = complexFibreRROrderOmega₀ ω₀ q := by
  set i := complexFibreRRChartAt (hSmooth := hSmooth) q
  have hi := complexFibreRRChartAt_mem (hSmooth := hSmooth) q
  have hzT : (φ j) q ∈ ((φ j).symm.trans (φ i)).source := by
    refine ⟨(φ j).map_source hj, ?_⟩
    change (φ j).symm ((φ j) q) ∈ (φ i).source
    rw [(φ j).left_inv hj]
    exact hi
  have htr := complexFibreRR_order_transfer (Fi := ω₀.val i) (Fj := ω₀.val j)
    (A := deriv ((φ j).symm.trans (φ i))) hzT
    ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j i).deriv _ hzT)
    (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O j i hzT)
    (fun w hw => by rw [ω₀.property.2.1 j i w hw]; ring)
  have hT : ((φ j).symm.trans (φ i)) ((φ j) q) = (φ i) q := by
    change (φ i) ((φ j).symm ((φ j) q)) = _
    rw [(φ j).left_inv hj]
  rw [htr.1, hT]
  rfl

variable {ω₀} (hω₀ : ω₀ ≠ 0)
include hω₀

theorem complexFibreRROrderOmega₀_ne_top (q : ComplexRationalPoint C σ) :
    complexFibreRROrderOmega₀ ω₀ q ≠ ⊤ := by
  intro htop
  set i := complexFibreRRChartAt (hSmooth := hSmooth) q
  have hi := complexFibreRRChartAt_mem (hSmooth := hSmooth) q
  have han : AnalyticAt ℂ (ω₀.val i) ((φ i) q) := ω₀.property.1 i _ ((φ i).map_source hi)
  have hz := meromorphicOrderAt_eq_top_iff.mp htop
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact hω₀ (complexFibreForm_eq_zero_of_eventuallyEq_zero C σ hSmooth ω₀ hi h)
  · obtain ⟨w, h1, h2⟩ := (h.and hz).exists
    exact h1 h2

omit hω₀ in
theorem complexFibreRROrderOmega₀_nonneg (q : ComplexRationalPoint C σ) :
    0 ≤ complexFibreRROrderOmega₀ ω₀ q :=
  (ω₀.property.1 _ _ ((φ _).map_source (complexFibreRRChartAt_mem (hSmooth := hSmooth) q))).meromorphicOrderAt_nonneg

/-- Away from finitely many points `ω₀` does not vanish. -/
theorem complexFibreRROrderOmega₀_finite :
    {q | (complexFibreRROrderOmega₀ ω₀ q).untop₀ ≠ 0}.Finite := by
  classical
  letI : CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ
  have hloc : ∀ q : ComplexRationalPoint C σ, ∃ U : Set (ComplexRationalPoint C σ),
      IsOpen U ∧ q ∈ U ∧ ∀ q' ∈ U, q' ≠ q → (complexFibreRROrderOmega₀ ω₀ q').untop₀ = 0 := by
    intro q
    set i := complexFibreRRChartAt (hSmooth := hSmooth) q
    have hi := complexFibreRRChartAt_mem (hSmooth := hSmooth) q
    have han : AnalyticAt ℂ (ω₀.val i) ((φ i) q) := ω₀.property.1 i _ ((φ i).map_source hi)
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (complexFibreForm_eq_zero_of_eventuallyEq_zero C σ hSmooth ω₀ hi h) hω₀
    · obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
      refine ⟨(φ i).source ∩ (φ i) ⁻¹' V,
        (φ i).continuousOn.isOpen_inter_preimage (φ i).open_source hVo, ⟨hi, hzV⟩, ?_⟩
      rintro q' ⟨hq's, hq'V⟩ hne
      have hne' : (φ i) q' ≠ (φ i) q := fun h => hne ((φ i).injOn hq's hi h)
      have hv : ω₀.val i ((φ i) q') ≠ 0 := hVsub hq'V hne'
      have han' : AnalyticAt ℂ (ω₀.val i) ((φ i) q') := ω₀.property.1 i _ ((φ i).map_source hq's)
      have ho : meromorphicOrderAt (ω₀.val i) ((φ i) q') = 0 := by
        rw [han'.meromorphicOrderAt_eq, han'.analyticOrderAt_eq_zero.mpr hv]
        rfl
      rw [← complexFibreRR_order_omega₀_chart ω₀ hq's, ho]
      rfl
  choose U hUo hqU hU using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun q _ => Set.mem_iUnion.mpr ⟨q, hqU q⟩)
  refine (t.finite_toSet).subset fun x hx => ?_
  obtain ⟨q, hqt, hxq⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  by_contra hxt
  have hne : x ≠ q := fun h => hxt (h ▸ hqt)
  exact hx (hU q x hxq hne)

/-- **The canonical divisor** `K = div ω₀`. -/
def complexFibreRRCanonicalDivisor : ComplexFibreAnalyticDivisor C σ :=
  Finsupp.ofSupportFinite (fun q => (complexFibreRROrderOmega₀ ω₀ q).untop₀)
    (complexFibreRROrderOmega₀_finite hω₀)

theorem complexFibreRRCanonicalDivisor_apply (q : ComplexRationalPoint C σ) :
    complexFibreRRCanonicalDivisor hω₀ q = (complexFibreRROrderOmega₀ ω₀ q).untop₀ := rfl

theorem complexFibreRRCanonicalDivisor_nonneg (q : ComplexRationalPoint C σ) :
    0 ≤ complexFibreRRCanonicalDivisor hω₀ q := by
  rw [complexFibreRRCanonicalDivisor_apply]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (complexFibreRROrderOmega₀_ne_top hω₀ q)
  have h0 := complexFibreRROrderOmega₀_nonneg (ω₀ := ω₀) q
  rw [← hn] at h0 ⊢
  exact_mod_cast h0

/-- In every chart, `ord ω₀ = K`. -/
theorem complexFibreRR_order_omega₀ {j : I} {z : ℂ} (hz : z ∈ (φ j).target) :
    meromorphicOrderAt (ω₀.val j) z =
      ((complexFibreRRCanonicalDivisor hω₀ ((φ j).symm z) : ℤ) : WithTop ℤ) := by
  have h := complexFibreRR_order_omega₀_chart ω₀ ((φ j).map_target hz)
  rw [(φ j).right_inv hz] at h
  rw [h, complexFibreRRCanonicalDivisor_apply,
    WithTop.coe_untop₀_of_ne_top (complexFibreRROrderOmega₀_ne_top hω₀ _)]

theorem complexFibreRR_omega₀_ne_zero {j : I} {z : ℂ} (hz : z ∈ (φ j).target)
    (hK : complexFibreRRCanonicalDivisor hω₀ ((φ j).symm z) = 0) : ω₀.val j z ≠ 0 := by
  have ho := complexFibreRR_order_omega₀ hω₀ hz
  rw [hK] at ho
  have han : AnalyticAt ℂ (ω₀.val j) z := ω₀.property.1 j z hz
  obtain ⟨c, hc0, hc⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero han.meromorphicAt
    (by exact_mod_cast ho)
  have := tendsto_nhds_unique (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hc
  rw [this]
  exact hc0

/-! ### `Ω(E) ⇄ L(K − E)` -/

variable (E : ComplexFibreAnalyticDivisor C σ)

open Classical in
/-- The finite set where the maps are normalised. -/
def complexFibreRRCanonicalSet : Finset (ComplexRationalPoint C σ) :=
  E.support ∪ (complexFibreRRCanonicalDivisor hω₀).support

theorem complexFibreRR_not_mem_canonicalSet {q : ComplexRationalPoint C σ}
    (hq : q ∉ complexFibreRRCanonicalSet hω₀ E) :
    E q = 0 ∧ complexFibreRRCanonicalDivisor hω₀ q = 0 := by
  classical
  simp only [complexFibreRRCanonicalSet, Finset.mem_union, Finsupp.mem_support_iff, not_or,
    not_not] at hq
  exact hq

theorem complexFibreRR_mem_canonicalSet_of {q : ComplexRationalPoint C σ}
    (hq : E q ≠ 0 ∨ complexFibreRRCanonicalDivisor hω₀ q ≠ 0) :
    q ∈ complexFibreRRCanonicalSet hω₀ E := by
  classical
  simpa [complexFibreRRCanonicalSet, Finset.mem_union, Finsupp.mem_support_iff] using hq

/-- `ω ↦ ω/ω₀`, as a family. -/
def complexFibreRROmegaToLFun (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth E) :
    complexFibreAnalyticLSubmodule C σ hSmooth (complexFibreRRCanonicalDivisor hω₀ - E) :=
  ⟨complexFibreRRNormalize (hSmooth := hSmooth) (complexFibreRRCanonicalSet hω₀ E)
      (complexFibreRRCanonicalDivisor hω₀ - E) (fun i z => ω.val i z / ω₀.val i z),
    complexFibreRRNormalize_memL _ _ (fun q hq => complexFibreRR_mem_canonicalSet_of hω₀ E (by
        by_contra h
        push_neg at h
        apply hq
        rw [Finsupp.coe_sub, Pi.sub_apply, h.1, h.2, sub_zero])) _
      (fun i z hz hS => by
        obtain ⟨hE, hK⟩ := complexFibreRR_not_mem_canonicalSet hω₀ E hS
        exact (ω.property.1 i z hz hE).div (ω₀.property.1 i z hz)
          (complexFibreRR_omega₀_ne_zero hω₀ hz hK))
      (fun i z hz _ => by
        have hm := complexFibreRROmega_meromorphicAt ω hz
        have hm₀ := (ω₀.property.1 i z hz).meromorphicAt
        refine ⟨hm.div hm₀, ?_⟩
        change _ ≤ meromorphicOrderAt (ω.val i * (ω₀.val i)⁻¹) z
        rw [meromorphicOrderAt_mul hm hm₀.inv, meromorphicOrderAt_inv,
          complexFibreRR_order_omega₀ hω₀ hz]
        have h1 := complexFibreRROmega_order_ge ω hz
        calc (((-(complexFibreRRCanonicalDivisor hω₀ - E) ((φ i).symm z)) : ℤ) : WithTop ℤ)
            = ((E ((φ i).symm z) : ℤ) : WithTop ℤ) +
                -((complexFibreRRCanonicalDivisor hω₀ ((φ i).symm z) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
              congr 1
              simp only [Finsupp.coe_sub, Pi.sub_apply]
              ring
          _ ≤ _ := add_le_add_left h1 _)
      (fun i j z hz _ => by
        change ω.val i z / ω₀.val i z = ω.val j _ / ω₀.val j _
        rw [ω.property.2.2.1 i j z hz, ω₀.property.2.1 i j z hz,
          mul_div_mul_right _ _ (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O i j hz)])⟩

theorem complexFibreRROmegaToLFun_eq (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth E)
    {i : I} {z : ℂ} (hz : z ∈ (φ i).target) (hS : (φ i).symm z ∉ complexFibreRRCanonicalSet hω₀ E) :
    (complexFibreRROmegaToLFun hω₀ E ω).val i z = ω.val i z / ω₀.val i z :=
  complexFibreRRNormalize_of_not_mem (complexFibreRRCanonicalSet hω₀ E)
    (complexFibreRRCanonicalDivisor hω₀ - E) (fun i z => ω.val i z / ω₀.val i z) hz hS

/-- `ω ↦ ω/ω₀ : Ω(E) → L(K − E)`. -/
def complexFibreRROmegaToL : complexFibreAnalyticOmegaSubmodule C σ hSmooth E →ₗ[ℂ]
    complexFibreAnalyticLSubmodule C σ hSmooth (complexFibreRRCanonicalDivisor hω₀ - E) where
  toFun := complexFibreRROmegaToLFun hω₀ E
  map_add' ω ω' := by
    apply complexFibreRRL_ext (complexFibreRRCanonicalSet hω₀ E)
    intro i z hz hS
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, complexFibreRROmegaToLFun_eq hω₀ E _ hz hS,
      complexFibreRROmegaToLFun_eq hω₀ E _ hz hS, complexFibreRROmegaToLFun_eq hω₀ E _ hz hS]
    change (ω.val i z + ω'.val i z) / _ = _
    rw [add_div]
  map_smul' c ω := by
    apply complexFibreRRL_ext (complexFibreRRCanonicalSet hω₀ E)
    intro i z hz hS
    rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      complexFibreRROmegaToLFun_eq hω₀ E _ hz hS, complexFibreRROmegaToLFun_eq hω₀ E _ hz hS]
    change (c * ω.val i z) / _ = c * _
    rw [mul_div_assoc]

theorem complexFibreRROmegaToL_injective :
    Function.Injective (complexFibreRROmegaToL hω₀ E) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  apply complexFibreRROmega_ext (complexFibreRRCanonicalSet hω₀ E)
  intro i z hz hS
  have h := congrFun (congrFun (congrArg Subtype.val hω) i) z
  change (complexFibreRROmegaToLFun hω₀ E ω).val i z = 0 at h
  rw [complexFibreRROmegaToLFun_eq hω₀ E ω hz hS] at h
  have h0 := complexFibreRR_omega₀_ne_zero hω₀ hz
    (complexFibreRR_not_mem_canonicalSet hω₀ E hS).2
  exact (div_eq_zero_iff.mp h).resolve_right h0

/-- `h ↦ h ω₀`, as a family. -/
def complexFibreRRLToOmegaFun
    (h : complexFibreAnalyticLSubmodule C σ hSmooth (complexFibreRRCanonicalDivisor hω₀ - E)) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth E :=
  ⟨complexFibreRRNormalize (hSmooth := hSmooth) (complexFibreRRCanonicalSet hω₀ E) E
      (fun i z => h.val i z * ω₀.val i z),
    complexFibreRRNormalize_memOmega _ _ (fun q hq =>
        complexFibreRR_mem_canonicalSet_of hω₀ E (Or.inl hq)) _
      (fun i z hz hS => by
        obtain ⟨hE, hK⟩ := complexFibreRR_not_mem_canonicalSet hω₀ E hS
        exact (h.property.1 i z hz (by
          simp only [Finsupp.coe_sub, Pi.sub_apply, hE, hK, sub_zero])).mul (ω₀.property.1 i z hz))
      (fun i z hz _ => by
        have hm := complexFibreRRL_meromorphicAt h hz
        have hm₀ := (ω₀.property.1 i z hz).meromorphicAt
        refine ⟨hm.mul hm₀, ?_⟩
        change _ ≤ meromorphicOrderAt (h.val i * ω₀.val i) z
        rw [meromorphicOrderAt_mul hm hm₀, complexFibreRR_order_omega₀ hω₀ hz]
        have h1 := complexFibreRRL_order_ge h hz
        calc ((E ((φ i).symm z) : ℤ) : WithTop ℤ)
            = (((-(complexFibreRRCanonicalDivisor hω₀ - E) ((φ i).symm z)) : ℤ) : WithTop ℤ) +
                ((complexFibreRRCanonicalDivisor hω₀ ((φ i).symm z) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]
              congr 1
              simp only [Finsupp.coe_sub, Pi.sub_apply]
              ring
          _ ≤ _ := add_le_add_left h1 _)
      (fun i j z hz _ => by
        change h.val i z * ω₀.val i z = h.val j _ * ω₀.val j _ * _
        rw [h.property.2.2.1 i j z hz, ω₀.property.2.1 i j z hz]
        ring)⟩

theorem complexFibreRRLToOmegaFun_eq
    (h : complexFibreAnalyticLSubmodule C σ hSmooth (complexFibreRRCanonicalDivisor hω₀ - E))
    {i : I} {z : ℂ} (hz : z ∈ (φ i).target) (hS : (φ i).symm z ∉ complexFibreRRCanonicalSet hω₀ E) :
    (complexFibreRRLToOmegaFun hω₀ E h).val i z = h.val i z * ω₀.val i z :=
  complexFibreRRNormalize_of_not_mem (complexFibreRRCanonicalSet hω₀ E) E
    (fun i z => h.val i z * ω₀.val i z) hz hS

/-- `h ↦ h ω₀ : L(K − E) → Ω(E)`. -/
def complexFibreRRLToOmega :
    complexFibreAnalyticLSubmodule C σ hSmooth (complexFibreRRCanonicalDivisor hω₀ - E) →ₗ[ℂ]
      complexFibreAnalyticOmegaSubmodule C σ hSmooth E where
  toFun := complexFibreRRLToOmegaFun hω₀ E
  map_add' h h' := by
    apply complexFibreRROmega_ext (complexFibreRRCanonicalSet hω₀ E)
    intro i z hz hS
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, complexFibreRRLToOmegaFun_eq hω₀ E _ hz hS,
      complexFibreRRLToOmegaFun_eq hω₀ E _ hz hS, complexFibreRRLToOmegaFun_eq hω₀ E _ hz hS]
    change (h.val i z + h'.val i z) * _ = _
    rw [add_mul]
  map_smul' c h := by
    apply complexFibreRROmega_ext (complexFibreRRCanonicalSet hω₀ E)
    intro i z hz hS
    rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      complexFibreRRLToOmegaFun_eq hω₀ E _ hz hS, complexFibreRRLToOmegaFun_eq hω₀ E _ hz hS]
    change (c * h.val i z) * _ = c * _
    rw [mul_assoc]

theorem complexFibreRRLToOmega_injective :
    Function.Injective (complexFibreRRLToOmega hω₀ E) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  apply complexFibreRRL_ext (complexFibreRRCanonicalSet hω₀ E)
  intro i z hz hS
  have h' := congrFun (congrFun (congrArg Subtype.val hh) i) z
  change (complexFibreRRLToOmegaFun hω₀ E h).val i z = 0 at h'
  rw [complexFibreRRLToOmegaFun_eq hω₀ E h hz hS] at h'
  have h0 := complexFibreRR_omega₀_ne_zero hω₀ hz
    (complexFibreRR_not_mem_canonicalSet hω₀ E hS).2
  exact (mul_eq_zero.mp h').resolve_right h0

theorem complexFibreAnalyticOmega_finiteDimensional :
    FiniteDimensional ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth E) := by
  haveI := complexFibreAnalyticL_finiteDimensional (hSmooth := hSmooth)
    (complexFibreRRCanonicalDivisor hω₀ - E)
  exact Module.Finite.of_injective _ (complexFibreRROmegaToL_injective hω₀ E)

/-- **`dim Ω(E) = h⁰(K − E)`.** -/
theorem complexFibreAnalyticOmega_finrank_eq :
    Module.finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth E) =
      Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth
        (complexFibreRRCanonicalDivisor hω₀ - E)) := by
  haveI := complexFibreAnalyticL_finiteDimensional (hSmooth := hSmooth)
    (complexFibreRRCanonicalDivisor hω₀ - E)
  haveI := complexFibreAnalyticOmega_finiteDimensional hω₀ E
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective
    (complexFibreRROmegaToL_injective hω₀ E))
    (LinearMap.finrank_le_finrank_of_injective (complexFibreRRLToOmega_injective hω₀ E))

end ArithCoh.Archimedean
