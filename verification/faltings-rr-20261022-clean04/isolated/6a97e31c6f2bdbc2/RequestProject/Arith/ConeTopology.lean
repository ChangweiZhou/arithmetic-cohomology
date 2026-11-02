module

public import RequestProject.Arith.TwoTermCone
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Topology of the compact cone cohomology

For finitely generated free abelian groups we prove:

* `isClosed_range_realify`: the lattice `ι(M)` is closed in `M_ℝ` (coordinates identify
  `(M_ℝ, ι(M))` with `(ℝⁿ, ℤⁿ)`, via a basis; the statement itself is basis-free);
* `Torus M = M_ℝ / M` is compact Hausdorff (`torus_compactSpace`, `torus_t2Space`);
* the AC6 maps `h1Incl : A_ℝ/A → H¹_cmp` and `h1Proj : H¹_cmp → T` are continuous
  (`continuous_h1Incl`, `continuous_h1Proj`), `T` carrying the subspace topology of the quotient of
  the discrete group `P₁`;
* `H²_cmp` is compact Hausdorff and the AC7 map is a **homeomorphism** `H²_cmp ≃ₜ F_ℝ / F`
  (`compactCone_h2_homeomorph`); it is a continuous bijection from a compact space onto a
  Hausdorff space (`Continuous.homeoOfEquivCompactToT2`);
* `H¹_cmp` is compact (`compactCone_h1_compactSpace`): it is a finite union of translates of the
  compact image of `A_ℝ/A`, indexed by the finite group `T`;
* `H¹_cmp` is Hausdorff (`compactCone_h1_t2Space`): the coboundaries are the cocycles whose real
  component lies in the closed lattice `ι(P₀)`;
* `A_ℝ/A` and `F_ℝ/F` are compact Hausdorff (`kerTorus_compact_t2`, `freeTorus_compact_t2`).

* `h1Incl : A_ℝ/A → H¹_cmp` is a closed embedding (`h1Incl_isClosedEmbedding`).

Not treated here: the topology of the character groups themselves (compact-open topology); the
duality theorems are isomorphisms of abstract groups.
-/

@[expose] public section

noncomputable section

open TensorProduct Topology

namespace ArithCoh

/-! ### Coordinates on `M_ℝ` -/

section Coordinates

variable (M : Type*) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The linear coordinate isomorphism `M_ℝ ≃ ℝⁿ` attached to a basis of `M`. -/
def coordLinear : ℝ ⊗[ℤ] M ≃ₗ[ℝ] (Module.Free.ChooseBasisIndex ℤ M → ℝ) :=
  ((Module.Free.chooseBasis ℤ M).baseChange ℝ).equivFun

/-- The coordinate homeomorphism `M_ℝ ≃ₜ ℝⁿ` (both sides carry their module topologies). -/
def coordHomeo : ℝ ⊗[ℤ] M ≃ₜ (Module.Free.ChooseBasisIndex ℤ M → ℝ) where
  toEquiv := (coordLinear M).toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap (R := ℝ) (coordLinear M).toLinearMap
  continuous_invFun :=
    IsModuleTopology.continuous_of_linearMap (R := ℝ) (coordLinear M).symm.toLinearMap

variable {M}

lemma coordHomeo_apply (y : ℝ ⊗[ℤ] M) : coordHomeo M y = coordLinear M y := rfl

lemma coordLinear_realify (m : M) (i : Module.Free.ChooseBasisIndex ℤ M) :
    coordLinear M (realify M m) i = ((Module.Free.chooseBasis ℤ M).repr m i : ℝ) := by
  simp [coordLinear, realify, Module.Basis.baseChange_repr_tmul]

lemma coordLinear_realify_symm (f : Module.Free.ChooseBasisIndex ℤ M → ℤ)
    (i : Module.Free.ChooseBasisIndex ℤ M) :
    coordLinear M (realify M ((Module.Free.chooseBasis ℤ M).equivFun.symm f)) i = f i := by
  rw [coordLinear_realify]
  have := congrFun ((Module.Free.chooseBasis ℤ M).equivFun.apply_symm_apply f) i
  rw [Module.Basis.equivFun_apply] at this
  rw [this]

/-- In coordinates the lattice `ι(M)` is exactly `ℤⁿ`. -/
lemma coord_image_range :
    coordHomeo M '' Set.range (realify M) = Set.univ.pi (fun _ => Set.range (Int.cast : ℤ → ℝ)) := by
  ext v
  simp only [Set.mem_image, Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩ i
    exact ⟨_, (coordLinear_realify m i).symm⟩
  · intro hv
    choose n hn using hv
    refine ⟨_, ⟨(Module.Free.chooseBasis ℤ M).equivFun.symm n, rfl⟩, ?_⟩
    ext i
    rw [coordHomeo_apply, coordLinear_realify_symm, hn i]

/-- **The lattice is closed.** `ι(M)` is a closed subset of `M_ℝ`. -/
theorem isClosed_range_realify : IsClosed (Set.range (realify M)) := by
  rw [← (coordHomeo M).isClosed_image, coord_image_range]
  exact isClosed_set_pi fun _ _ => Int.isClosedEmbedding_coe_real.isClosed_range

/-- Every point of `M_ℝ` is congruent modulo `ι(M)` to one with coordinates in `[0, 1]`. -/
lemma exists_fundamental (y : ℝ ⊗[ℤ] M) :
    ∃ m : M, coordHomeo M (y - realify M m) ∈
      Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
  refine ⟨(Module.Free.chooseBasis ℤ M).equivFun.symm (fun i => ⌊coordLinear M y i⌋), ?_⟩
  intro i _
  rw [coordHomeo_apply, map_sub, Pi.sub_apply, coordLinear_realify_symm]
  constructor
  · linarith [Int.floor_le (coordLinear M y i)]
  · linarith [Int.lt_floor_add_one (coordLinear M y i)]

/-- **The torus is Hausdorff.** -/
instance torus_t2Space : T2Space (Torus M) := by
  haveI : IsClosed ((LinearMap.range (realify M)).toAddSubgroup : Set (ℝ ⊗[ℤ] M)) := by
    show IsClosed (Set.range (realify M))
    exact isClosed_range_realify
  exact inferInstanceAs (T2Space ((ℝ ⊗[ℤ] M) ⧸ (LinearMap.range (realify M)).toAddSubgroup))

/-- **The torus is compact.** -/
instance torus_compactSpace : CompactSpace (Torus M) := by
  let K := (coordHomeo M) ⁻¹' Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := by
    show IsCompact ((coordHomeo M) ⁻¹' _)
    rw [← (coordHomeo M).image_symm]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (coordHomeo M).symm.continuous
  refine ⟨?_⟩
  have himg : (LinearMap.range (realify M)).mkQ '' K = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro w
    induction w using Submodule.Quotient.induction_on with
    | _ y =>
    obtain ⟨m, hm⟩ := exists_fundamental y
    refine ⟨y - realify M m, hm, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (LinearMap.mem_range_self _ m)
  rw [← himg]
  exact hK.image (continuous_quot_mk)

end Coordinates

/-! ### Continuity of the AC6 maps -/

variable {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] (d : P0 →ₗ[ℤ] P1)

section Continuity

variable [TopologicalSpace P1]

/-- `h1Incl : A_ℝ / A → H¹_cmp` is continuous. -/
theorem continuous_h1Incl : Continuous (h1Incl d) := by
  rw [continuous_quot_lift_iff]
  refine continuous_quot_mk.comp ?_
  exact (continuous_const.prodMk
    (IsModuleTopology.continuous_of_linearMap (R := ℝ) (kerInclR d))).subtype_mk _

/-- `h1Proj : H¹_cmp → T` is continuous, for the quotient topology on `coker d` and the subspace
topology on `T`. -/
theorem continuous_h1Proj : Continuous (h1Proj d) := by
  rw [continuous_quot_lift_iff]
  exact (continuous_quot_mk.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _

end Continuity

/-- The AC7 map `H²_cmp → F_ℝ / F` is continuous. -/
theorem continuous_h2Map : Continuous (h2Map d) := by
  rw [continuous_quot_lift_iff]
  exact continuous_quot_mk.comp (IsModuleTopology.continuous_of_linearMap (R := ℝ) _)

/-! ### `H²_cmp` is compact Hausdorff, and AC7 is a homeomorphism -/

section H2

/-- The quotient `P₁_ℝ / P₁ → H²_cmp` (continuous and surjective). -/
def torusToH2 : Torus P1 →ₗ[ℤ] H2cmp d :=
  Submodule.mapQ _ _ LinearMap.id (by
    rintro _ ⟨q, rfl⟩
    exact ⟨(q, 0), by simp⟩)

lemma torusToH2_surjective : Function.Surjective (torusToH2 d) := by
  intro w
  induction w using Submodule.Quotient.induction_on with
  | _ y => exact ⟨Submodule.Quotient.mk y, rfl⟩

lemma continuous_torusToH2 : Continuous (torusToH2 d) := by
  rw [continuous_quot_lift_iff]
  exact continuous_quot_mk

variable [Module.Free ℤ P1] [Module.Finite ℤ P1]

/-- `H²_cmp` is compact. -/
instance compactCone_h2_compactSpace : CompactSpace (H2cmp d) :=
  ⟨by simpa [(torusToH2_surjective d).range_eq] using isCompact_range (continuous_torusToH2 d)⟩

omit [Module.Free ℤ P1] [Module.Finite ℤ P1] in
/-- `F = coker d / torsion` is torsion-free. -/
lemma freeCoker_torsionFree : Module.IsTorsionFree ℤ (FreeCoker d) := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot, eq_bot_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | _ b =>
  obtain ⟨n, hn, hnb⟩ := (mem_torsion_int_iff _).1 hx
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hnb
  obtain ⟨m, hm, hmb⟩ := (mem_torsion_int_iff _).1 hnb
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  exact (mem_torsion_int_iff _).2 ⟨m * n, mul_ne_zero hm hn, by rw [mul_smul, hmb]⟩

instance freeCoker_free : Module.Free ℤ (FreeCoker d) := by
  haveI := freeCoker_torsionFree d
  exact Module.free_of_finite_type_torsion_free'

/-- **AC7, topological form.** For `P₁` finitely generated free, the AC7 isomorphism
`H²_cmp(P) ≃ F_ℝ / F` is a homeomorphism (between compact Hausdorff groups). -/
def compactCone_h2_homeomorph : H2cmp d ≃ₜ Torus (FreeCoker d) :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _ (compactCone_h2 d).toEquiv (continuous_h2Map d)

lemma compactCone_h2_homeomorph_apply (w : H2cmp d) :
    compactCone_h2_homeomorph d w = compactCone_h2 d w := rfl

/-- `H²_cmp` is Hausdorff. -/
instance compactCone_h2_t2Space : T2Space (H2cmp d) :=
  (compactCone_h2_homeomorph d).isEmbedding.t2Space

end H2

/-! ### `H¹_cmp` is compact -/

section H1

variable [TopologicalSpace P1] [DiscreteTopology P1]

/-- Translations of `H¹_cmp` are continuous. -/
lemma continuous_h1_add_left (w : H1cmp d) : Continuous (fun x : H1cmp d => w + x) := by
  induction w using Submodule.Quotient.induction_on with
  | _ z =>
  rw [continuous_quot_lift_iff]
  have : (fun x : H1cmp d => Submodule.Quotient.mk z + x) ∘ (B1cmp d).mkQ =
      (B1cmp d).mkQ ∘ (fun y : Z1cmp d => z + y) := by
    ext y; simp
  rw [this]
  refine continuous_quot_mk.comp ?_
  exact (continuous_const.add continuous_subtype_val).subtype_mk _

variable [Module.Free ℤ P0] [Module.Finite ℤ P0] [Module.Finite ℤ P1]

omit [TopologicalSpace P1] [DiscreteTopology P1] [Module.Free ℤ P0] [Module.Finite ℤ P0] in
/-- The torsion `T` of a finitely generated cokernel is finite. -/
lemma torCoker_finite : Finite (torCoker d) := by
  haveI : Module.Finite ℤ (torCoker d) := inferInstance
  exact Module.finite_of_fg_torsion _ (fun t => by
    obtain ⟨n, hn, h⟩ := (mem_torsion_int_iff _).1 t.2
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, Subtype.ext h⟩)

/-- **`H¹_cmp` is compact** (for `P₀`, `P₁` finitely generated free, `P₁` discrete). -/
theorem compactCone_h1_compactSpace : CompactSpace (H1cmp d) := by
  haveI := torCoker_finite d
  haveI : Module.Free ℤ (kerD d) := Module.free_of_finite_type_torsion_free'
  have hK : IsCompact (Set.range (h1Incl d)) := isCompact_range (continuous_h1Incl d)
  choose w hw using (compactCone_h1_exact d).2.2
  have hcover : (Set.univ : Set (H1cmp d)) =
      ⋃ t : torCoker d, (fun x => w t + x) '' Set.range (h1Incl d) := by
    symm
    rw [Set.eq_univ_iff_forall]
    intro x
    rw [Set.mem_iUnion]
    refine ⟨h1Proj d x, -w (h1Proj d x) + x, ?_, by simp⟩
    rw [← LinearMap.coe_range, SetLike.mem_coe, ← LinearMap.exact_iff.1 (compactCone_h1_exact d).2.1,
      LinearMap.mem_ker, map_add, map_neg, hw, neg_add_cancel]
  refine ⟨?_⟩
  rw [hcover]
  exact isCompact_iUnion fun t => hK.image (continuous_h1_add_left d (w t))

end H1

end ArithCoh

namespace ArithCoh

variable {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] (d : P0 →ₗ[ℤ] P1)
  [TopologicalSpace P1] [DiscreteTopology P1]
  [Module.Free ℤ P0] [Module.Finite ℤ P0] [Module.Free ℤ P1]

omit [TopologicalSpace P1] [DiscreteTopology P1] [Module.Free ℤ P0] [Module.Finite ℤ P0] in
/-- The coboundaries are the cocycles whose real component lies in the lattice `ι(P₀)`
(uses that `P₁` is torsion-free). -/
lemma B1cmp_eq_preimage (z : Z1cmp d) :
    z ∈ B1cmp d ↔ z.1.2 ∈ Set.range (realify P0) := by
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨p, rfl⟩
  · rintro ⟨p, hp⟩
    obtain ⟨⟨q, x⟩, hqx⟩ := z
    simp only at hp
    subst hp
    rw [mem_Z1cmp, realMap_realify] at hqx
    have h0 : realify P1 (q - d p) = 0 := by rw [map_sub, hqx, sub_self]
    have ht := (realify_eq_zero_iff _).1 h0
    obtain ⟨n, hn, hnq⟩ := (mem_torsion_int_iff _).1 ht
    have hq : q = d p := sub_eq_zero.1 ((smul_eq_zero.1 hnq).resolve_left hn)
    subst hq
    exact ⟨p, rfl⟩

/-- **`H¹_cmp` is Hausdorff** (for `P₀` finitely generated free and `P₁` free, discrete): the
coboundaries form a closed subgroup of the cocycles. -/
theorem compactCone_h1_t2Space : T2Space (H1cmp d) := by
  haveI : IsClosed ((B1cmp d).toAddSubgroup : Set (Z1cmp d)) := by
    have : ((B1cmp d).toAddSubgroup : Set (Z1cmp d)) =
        (fun z : Z1cmp d => z.1.2) ⁻¹' Set.range (realify P0) := by
      ext z; exact B1cmp_eq_preimage d z
    rw [this]
    exact isClosed_range_realify.preimage (continuous_snd.comp continuous_subtype_val)
  exact inferInstanceAs (T2Space ((Z1cmp d) ⧸ (B1cmp d).toAddSubgroup))

omit [TopologicalSpace P1] [DiscreteTopology P1] [Module.Free ℤ P1] in
/-- `A_ℝ / A` is compact Hausdorff (for `P₀` finitely generated free). -/
theorem kerTorus_compact_t2 : CompactSpace (Torus (kerD d)) ∧ T2Space (Torus (kerD d)) := by
  haveI : Module.Free ℤ (kerD d) := Module.free_of_finite_type_torsion_free'
  exact ⟨inferInstance, inferInstance⟩

omit [TopologicalSpace P1] [DiscreteTopology P1] [Module.Free ℤ P0] [Module.Finite ℤ P0]
  [Module.Free ℤ P1] in
/-- `F_ℝ / F` is compact Hausdorff (for `P₁` finitely generated free). -/
theorem freeTorus_compact_t2 [Module.Finite ℤ P1] :
    CompactSpace (Torus (FreeCoker d)) ∧ T2Space (Torus (FreeCoker d)) :=
  ⟨inferInstance, inferInstance⟩

/-- **`h1Incl : A_ℝ/A → H¹_cmp` is a closed embedding** (continuous injective map from a compact
space to a Hausdorff space). -/
theorem h1Incl_isClosedEmbedding : IsClosedEmbedding (h1Incl d) := by
  haveI := (kerTorus_compact_t2 d).1
  haveI := compactCone_h1_t2Space d
  exact (continuous_h1Incl d).isClosedEmbedding (compactCone_h1_exact d).1

end ArithCoh
