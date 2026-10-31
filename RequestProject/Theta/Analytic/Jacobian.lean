module

public import RequestProject.Theta.Core.Theta
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The abstract Jacobian `ℂ^ι ⧸ (ℤ^ι + Ωℤ^ι)` (milestone T2, `Jacobian.lean`)

For `Ω : Matrix ι ι ℂ` with `Im Ω` positive definite:

* `periodGen Ω : ι ⊕ ι → (ι → ℂ)`: the generators `eᵢ` and the columns `Ω eⱼ`;
* `periodLattice Ω = ℤ^ι + Ωℤ^ι` (as `Submodule ℤ (ι → ℂ)`), with `mem_periodLattice_iff`;
* `periodBasis hΩ`: the generators form an `ℝ`-basis of `ι → ℂ`
  (`linearIndependent_periodGen`, `coe_periodBasis`);
* `periodLattice_discreteTopology`, `span_real_periodLattice`, `periodLattice_isZLattice`;
* `Jac Ω = (ι → ℂ) ⧸ periodLattice Ω`, its projection `Jac.mk`, and, under
  `[Fact (IsSiegel Ω)]`, the instances `T2Space`, `CompactSpace`, `ChartedSpace (ι → ℂ)` and
  `IsManifold 𝓘(ℂ, ι → ℂ) ω` (the complex-manifold structure; transitions are locally
  translations by lattice vectors).

The chart construction generalises `ThetaFamily/AbelPeriod{Atlas,ChartTransitions,
ComplexManifold}.lean` to an arbitrary discrete subgroup; nothing from X_σ is imported.
-/

@[expose] public noncomputable section

open Complex Matrix Set Module Submodule
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι]

/-! ### The period lattice -/

open scoped Classical in
/-- The generators of the period lattice: `eᵢ` (left) and the `j`-th column of `Ω` (right). -/
def periodGen (Ω : Matrix ι ι ℂ) : ι ⊕ ι → (ι → ℂ)
  | .inl i => Pi.single i 1
  | .inr j => fun k => Ω k j

/-- The period lattice `ℤ^ι + Ωℤ^ι`. -/
def periodLattice (Ω : Matrix ι ι ℂ) : Submodule ℤ (ι → ℂ) := span ℤ (range (periodGen Ω))

theorem sum_smul_periodGen (Ω : Matrix ι ι ℂ) (c : ι ⊕ ι → ℤ) :
    ∑ x, c x • periodGen Ω x = intVec (c ∘ Sum.inl) + Ω *ᵥ intVec (c ∘ Sum.inr) := by
  classical
  rw [Fintype.sum_sum_type]
  funext k
  simp only [periodGen, Pi.add_apply, Finset.sum_apply, zsmul_eq_mul,
    intVec, Function.comp_apply, mulVec, dotProduct]
  congr 1
  · convert (Finset.sum_ite_eq Finset.univ k fun i => ((c (Sum.inl i) : ℤ) : ℂ)) using 2 <;>
      simp [eq_comm, Pi.single_apply]
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem mem_periodLattice_iff (Ω : Matrix ι ι ℂ) (v : ι → ℂ) :
    v ∈ periodLattice Ω ↔ ∃ m n : ι → ℤ, v = intVec m + Ω *ᵥ intVec n := by
  rw [periodLattice, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c ∘ Sum.inl, c ∘ Sum.inr, sum_smul_periodGen Ω c⟩
  · rintro ⟨m, n, rfl⟩
    refine ⟨Sum.elim m n, ?_⟩
    rw [sum_smul_periodGen]
    rfl

theorem intVec_add_mulVec_mem_periodLattice (Ω : Matrix ι ι ℂ) (m n : ι → ℤ) :
    intVec m + Ω *ᵥ intVec n ∈ periodLattice Ω :=
  (mem_periodLattice_iff Ω _).2 ⟨m, n, rfl⟩

theorem intVec_mem_periodLattice (Ω : Matrix ι ι ℂ) (m : ι → ℤ) :
    intVec m ∈ periodLattice Ω := by
  have h := intVec_add_mulVec_mem_periodLattice Ω m 0
  have h0 : intVec (0 : ι → ℤ) = 0 := by funext i; simp [intVec]
  rwa [h0, mulVec_zero, add_zero] at h

theorem mulVec_intVec_mem_periodLattice (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    Ω *ᵥ intVec n ∈ periodLattice Ω := by
  have h := intVec_add_mulVec_mem_periodLattice Ω 0 n
  have h0 : intVec (0 : ι → ℤ) = 0 := by funext i; simp [intVec]
  rwa [h0, zero_add] at h

/-! ### The real basis -/

theorem linearIndependent_periodGen {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    LinearIndependent ℝ (periodGen Ω) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcomp : ∀ k, ∑ i, ((g (Sum.inl i) : ℝ) : ℂ) * (Pi.single i (1 : ℂ) : ι → ℂ) k +
      ∑ j, ((g (Sum.inr j) : ℝ) : ℂ) * Ω k j = 0 := by
    intro k
    have := congrFun hg k
    rw [Fintype.sum_sum_type] at this
    simpa [periodGen, Finset.sum_apply, Complex.real_smul] using this
  -- imaginary parts: `Im Ω · c = 0`
  set c : ι → ℝ := fun j => g (Sum.inr j)
  have him : (Ω.map Complex.im) *ᵥ c = 0 := by
    funext k
    have := congrArg Complex.im (hcomp k)
    rw [Complex.add_im, Complex.im_sum, Complex.im_sum, Complex.zero_im] at this
    have h1 : ∀ i, (((g (Sum.inl i) : ℝ) : ℂ) * (Pi.single i (1 : ℂ) : ι → ℂ) k).im = 0 := by
      intro i
      by_cases h : k = i
      · subst h; simp
      · simp [h]
    simp only [h1, Finset.sum_const_zero, zero_add, Complex.im_ofReal_mul] at this
    simpa [mulVec, dotProduct, c, mul_comm] using this
  have hc : c = 0 := by
    by_contra hne
    have hpos := hΩ.dotProduct_mulVec_pos hne
    rw [him, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  intro x
  rcases x with i | j
  · have := congrArg Complex.re (hcomp i)
    have hcj : ∀ j, g (Sum.inr j) = 0 := fun j => congrFun hc j
    simp only [hcj, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    simpa [Pi.single_apply] using this
  · exact congrFun hc j

theorem card_sum_eq_finrank : Fintype.card (ι ⊕ ι) = finrank ℝ (ι → ℂ) := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_sum]
  ring

/-- For `Im Ω > 0` the generators `eᵢ, Ω eⱼ` form an `ℝ`-basis of `ι → ℂ`. -/
def periodBasis {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) : Basis (ι ⊕ ι) ℝ (ι → ℂ) :=
  Basis.mk (linearIndependent_periodGen hΩ)
    ((linearIndependent_periodGen hΩ).span_eq_top_of_card_eq_finrank' card_sum_eq_finrank).ge

@[simp] theorem coe_periodBasis {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    ⇑(periodBasis hΩ) = periodGen Ω :=
  Basis.coe_mk _ _

theorem periodLattice_eq_span_basis {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    periodLattice Ω = span ℤ (range (periodBasis hΩ)) := by
  rw [coe_periodBasis]; rfl

theorem periodLattice_discreteTopology {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    DiscreteTopology (periodLattice Ω) := by
  rw [periodLattice_eq_span_basis hΩ]
  infer_instance

theorem span_real_periodLattice {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    span ℝ (periodLattice Ω : Set (ι → ℂ)) = ⊤ := by
  rw [periodLattice_eq_span_basis hΩ]
  exact ZSpan.span_top (periodBasis hΩ)

/-- `ℤ^ι + Ωℤ^ι` is a full `ℤ`-lattice in `ι → ℂ` when `Im Ω > 0`. -/
theorem periodLattice_isZLattice {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    haveI := periodLattice_discreteTopology hΩ
    IsZLattice ℝ (periodLattice Ω) :=
  haveI := periodLattice_discreteTopology hΩ
  ⟨span_real_periodLattice hΩ⟩

/-! ### The Jacobian -/

/-- The abstract Jacobian (complex torus) `ℂ^ι ⧸ (ℤ^ι + Ωℤ^ι)`. -/
abbrev Jac (Ω : Matrix ι ι ℂ) := (ι → ℂ) ⧸ (periodLattice Ω).toAddSubgroup

/-- The projection `ℂ^ι → Jac Ω`. -/
def Jac.mk (Ω : Matrix ι ι ℂ) : (ι → ℂ) →+ Jac Ω :=
  QuotientAddGroup.mk' (periodLattice Ω).toAddSubgroup

theorem Jac.mk_apply (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    Jac.mk Ω z = (z : Jac Ω) := rfl

theorem Jac.continuous_mk (Ω : Matrix ι ι ℂ) : Continuous (Jac.mk Ω) :=
  QuotientAddGroup.continuous_mk

theorem Jac.mk_surjective (Ω : Matrix ι ι ℂ) : Function.Surjective (Jac.mk Ω) :=
  QuotientAddGroup.mk'_surjective _

theorem Jac.mk_eq_mk_iff (Ω : Matrix ι ι ℂ) (z w : ι → ℂ) :
    Jac.mk Ω z = Jac.mk Ω w ↔ z - w ∈ periodLattice Ω := by
  rw [Jac.mk, QuotientAddGroup.mk'_eq_mk']
  constructor
  · rintro ⟨h, hh, he⟩
    have : z - w = -h := by rw [← he]; abel
    rw [this]
    exact neg_mem hh
  · intro h
    exact ⟨-(z - w), neg_mem h, by abel⟩

theorem Jac.mk_add_lattice (Ω : Matrix ι ι ℂ) (z : ι → ℂ) {v : ι → ℂ}
    (hv : v ∈ periodLattice Ω) : Jac.mk Ω (z + v) = Jac.mk Ω z := by
  rw [Jac.mk_eq_mk_iff, add_sub_cancel_left]
  exact hv

theorem Jac.isQuotientMap_mk (Ω : Matrix ι ι ℂ) : Topology.IsQuotientMap (Jac.mk Ω) :=
  QuotientAddGroup.isQuotientMap_mk _

section Instances

variable (Ω : Matrix ι ι ℂ) [hΩ : Fact (IsSiegel Ω)]

instance periodLattice_discreteTopology_inst : DiscreteTopology (periodLattice Ω) :=
  periodLattice_discreteTopology hΩ.out.2

instance periodLattice_isZLattice_inst : IsZLattice ℝ (periodLattice Ω) :=
  ⟨span_real_periodLattice hΩ.out.2⟩

instance periodLattice_isClosed :
    IsClosed ((periodLattice Ω).toAddSubgroup : Set (ι → ℂ)) := by
  letI : DiscreteTopology (periodLattice Ω).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (periodLattice Ω))
  exact AddSubgroup.isClosed_of_discrete

instance Jac.t2Space : T2Space (Jac Ω) := by infer_instance

instance Jac.compactSpace : CompactSpace (Jac Ω) := by
  have h := IsZLattice.isCompact_range_of_periodic (E := ι → ℂ) (periodLattice Ω) (Jac.mk Ω)
    (Jac.continuous_mk Ω) fun z w hw => Jac.mk_add_lattice Ω z hw
  rw [Set.range_eq_univ.mpr (Jac.mk_surjective Ω)] at h
  exact isCompact_univ_iff.mp h

theorem Jac.isCoveringMap_mk : IsCoveringMap (Jac.mk Ω) := by
  letI : DiscreteTopology (periodLattice Ω).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (periodLattice Ω))
  exact ((periodLattice Ω).toAddSubgroup.isAddQuotientCoveringMap_of_comm
    DiscreteTopology.isDiscrete).isCoveringMap

/-- A local inverse of the projection around each point of the Jacobian. -/
def Jac.chartData (q : Jac Ω) :
    {c : OpenPartialHomeomorph (Jac Ω) (ι → ℂ) //
      q ∈ c.source ∧ (c.symm : (ι → ℂ) → Jac Ω) = Jac.mk Ω} := by
  let x := Classical.choose (Jac.mk_surjective Ω q)
  have hx := Classical.choose_spec (Jac.mk_surjective Ω q)
  let h := (Jac.isCoveringMap_mk Ω).isLocalHomeomorph x
  let e := Classical.choose h
  have he := (Classical.choose_spec h).1
  have heq := (Classical.choose_spec h).2
  refine ⟨e.symm, ?_, heq.symm⟩
  change q ∈ e.target
  rw [← hx]
  change Jac.mk Ω x ∈ e.target
  rw [heq]
  exact e.map_source he

/-- The chart of `Jac Ω` at `q`: an inverse of the projection near `q`. -/
def Jac.chart (q : Jac Ω) : OpenPartialHomeomorph (Jac Ω) (ι → ℂ) :=
  (Jac.chartData Ω q).val

theorem Jac.mem_chart_source (q : Jac Ω) : q ∈ (Jac.chart Ω q).source :=
  (Jac.chartData Ω q).property.1

theorem Jac.chart_symm (q : Jac Ω) :
    ((Jac.chart Ω q).symm : (ι → ℂ) → Jac Ω) = Jac.mk Ω :=
  (Jac.chartData Ω q).property.2

theorem Jac.mk_chart (q x : Jac Ω) (hx : x ∈ (Jac.chart Ω q).source) :
    Jac.mk Ω (Jac.chart Ω q x) = x := by
  rw [← Jac.chart_symm Ω q]
  exact (Jac.chart Ω q).left_inv hx

instance Jac.chartedSpace : ChartedSpace (ι → ℂ) (Jac Ω) where
  atlas := Set.range (Jac.chart Ω)
  chartAt := Jac.chart Ω
  mem_chart_source := Jac.mem_chart_source Ω
  chart_mem_atlas q := ⟨q, rfl⟩

/-- The change of charts between the charts at `q` and at `r`. -/
def Jac.chartTransition (q r : Jac Ω) : OpenPartialHomeomorph (ι → ℂ) (ι → ℂ) :=
  (Jac.chart Ω q).symm.trans (Jac.chart Ω r)

theorem Jac.chartTransition_sub_mem (q r : Jac Ω) (z : ι → ℂ)
    (hz : z ∈ (Jac.chartTransition Ω q r).source) :
    Jac.chartTransition Ω q r z - z ∈ periodLattice Ω := by
  rw [← Jac.mk_eq_mk_iff]
  change Jac.mk Ω (Jac.chart Ω r ((Jac.chart Ω q).symm z)) = Jac.mk Ω z
  exact (Jac.mk_chart Ω r _ hz.2).trans (congrFun (Jac.chart_symm Ω q) z)

/-- The transition minus the identity, as a map into the (discrete) lattice. -/
def Jac.chartDifference (q r : Jac Ω) (z : (Jac.chartTransition Ω q r).source) :
    periodLattice Ω :=
  ⟨Jac.chartTransition Ω q r z.val - z.val, Jac.chartTransition_sub_mem Ω q r z.val z.property⟩

theorem Jac.chartDifference_continuous (q r : Jac Ω) :
    Continuous (Jac.chartDifference Ω q r) :=
  ((Jac.chartTransition Ω q r).continuousOn_toFun.restrict.sub
    continuous_subtype_val).subtype_mk _

/-- Chart transitions of `Jac Ω` are locally translations by lattice vectors. -/
theorem Jac.chartTransition_locally_translation (q r : Jac Ω) (z : ι → ℂ)
    (hz : z ∈ (Jac.chartTransition Ω q r).source) :
    ∃ ell : periodLattice Ω, ∃ W : Set (ι → ℂ), IsOpen W ∧ z ∈ W ∧
      W ⊆ (Jac.chartTransition Ω q r).source ∧
      ∀ w ∈ W, Jac.chartTransition Ω q r w = w + ell.val := by
  let T := Jac.chartTransition Ω q r
  let δ := Jac.chartDifference Ω q r
  have hδ : IsLocallyConstant δ :=
    (IsLocallyConstant.iff_continuous δ).mpr (Jac.chartDifference_continuous Ω q r)
  obtain ⟨U, hU, hzU, hconst⟩ := hδ.exists_open ⟨z, hz⟩
  refine ⟨δ ⟨z, hz⟩, Subtype.val '' U, T.open_source.isOpenMap_subtype_val U hU,
    ⟨⟨z, hz⟩, hzU, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨w, _, rfl⟩
    exact w.property
  · rintro _ ⟨w, hw, rfl⟩
    have he := congrArg Subtype.val (hconst w hw)
    change T w.val - w.val = (δ ⟨z, hz⟩).val at he
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp he)

theorem Jac.chartTransition_contDiffOn (q r : Jac Ω) :
    ContDiffOn ℂ ω (Jac.chartTransition Ω q r) (Jac.chartTransition Ω q r).source := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  obtain ⟨ell, W, hW, hzW, _, he⟩ := Jac.chartTransition_locally_translation Ω q r z hz
  refine ⟨W, hW, hzW, ?_⟩
  exact (contDiff_id.add contDiff_const).contDiffOn.congr (fun w hw => he w hw.2)

/-- `Jac Ω` is a compact complex manifold of dimension `card ι`. -/
instance Jac.complexManifold : IsManifold 𝓘(ℂ, ι → ℂ) ω (Jac Ω) := by
  apply isManifold_of_contDiffOn 𝓘(ℂ, ι → ℂ) ω (Jac Ω)
  rintro _ _ ⟨q, rfl⟩ ⟨r, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, Set.range_id, inter_univ] using
      Jac.chartTransition_contDiffOn Ω q r

end Instances

end ArithCoh.Theta
