import ActualLocalUnitSystem

/-!
# Actual local unit automorphisms with the Ism conditions

IUT II Example 1.8(iv), p.39: Galois-equivariant automorphisms of the
local unit quotient, continuous in the ind-system, preserving the image
of prequotient H-invariant units for every open subgroup H.

The objects in this file are the actual PadicAlgCl unit quotient and its
finite-extension topological stages. Continuity is recorded by continuous
factorizations through actual finite stages, in both directions. No arbitrary
local module, abstract group action, or scalar comparison is substituted.

This constructs the underlying automorphism group and its action. It does not
yet furnish the source's countable cofinal presentation, the compact topology
on Ism, or the group-theoretic reconstruction from an abstract Galois group.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualLocalIsometries

open ActualGaloisUnits ActualLocalUnitSystem

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- A map of the actual finite-extension topological system, expressed on its
jointly covered underlying group. Every finite stage factors continuously
through a finite target stage. The finite stages themselves are retained. -/
def IndContinuous (f : UnitsModTorsion p →* UnitsModTorsion p) : Prop :=
  ∀ E : FiniteExtension p K, ∃ F : FiniteExtension p K,
    ∃ g : StageQuotient p K E →* StageQuotient p K F,
      Continuous g ∧ ∀ x, quotientEmbedding p K F (g x) =
        f (quotientEmbedding p K E x)

theorem indContinuous_id : IndContinuous p K (MonoidHom.id (UnitsModTorsion p)) := by
  intro E
  exact ⟨E, MonoidHom.id _, continuous_id, fun _ => rfl⟩

theorem indContinuous_comp {f g : UnitsModTorsion p →* UnitsModTorsion p}
    (hf : IndContinuous p K f) (hg : IndContinuous p K g) :
    IndContinuous p K (f.comp g) := by
  intro E
  obtain ⟨F, gE, hgE, hE⟩ := hg E
  obtain ⟨L, fF, hfF, hF⟩ := hf F
  refine ⟨L, fF.comp gE, hfF.comp hgE, ?_⟩
  intro x
  change quotientEmbedding p K L (fF (gE x)) = f (g (quotientEmbedding p K E x))
  rw [hF, hE]

/-- The genuine field-induced Galois action is a continuous map of these stages. -/
theorem indContinuous_galois (σ : GK p K) :
    IndContinuous p K (quotientActionMap K σ) := by
  intro E
  exact ⟨galoisStage p K σ E, quotientGalois p K σ E,
    quotientGalois_continuous p K σ E, quotientEmbedding_galois p K σ E⟩

/-- Equivariance for the actual absolute Galois action. -/
def GaloisEquivariant (f : MulAut (UnitsModTorsion p)) : Prop :=
  ∀ (σ : GK p K) (x : UnitsModTorsion p), f (σ • x) = σ • f x

/-- Preserve precisely the images of invariant units, not all quotient invariants. -/
def PreservesUnitLattices (f : MulAut (UnitsModTorsion p)) : Prop :=
  ∀ (H : Subgroup (GK p K)), IsOpen (H : Set (GK p K)) →
    ∀ x : UnitsModTorsion p, f x ∈ invariantLattice K H ↔ x ∈ invariantLattice K H

/-- The source's native Ism automorphism conditions on the actual unit data. -/
def ismSubgroup : Subgroup (MulAut (UnitsModTorsion p)) where
  carrier := {f | IndContinuous p K f.toMonoidHom ∧
    IndContinuous p K f.symm.toMonoidHom ∧
    GaloisEquivariant p K f ∧ PreservesUnitLattices p K f}
  one_mem' := by
    refine ⟨indContinuous_id p K, indContinuous_id p K, ?_, ?_⟩
    · intro σ x
      rfl
    · intro H hH x
      rfl
  mul_mem' {f g} hf hg := by
    rcases hf with ⟨hfc, hfi, hfg, hfl⟩
    rcases hg with ⟨hgc, hgi, hgg, hgl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact indContinuous_comp p K hfc hgc
    · exact indContinuous_comp p K hgi hfi
    · intro σ x
      change f (g (σ • x)) = σ • f (g x)
      rw [hgg, hfg]
    · intro H hH x
      change f (g x) ∈ invariantLattice K H ↔ x ∈ invariantLattice K H
      exact (hfl H hH (g x)).trans (hgl H hH x)
  inv_mem' {f} hf := by
    rcases hf with ⟨hfc, hfi, hfg, hfl⟩
    refine ⟨hfi, hfc, ?_, ?_⟩
    · intro σ x
      change f.symm (σ • x) = σ • f.symm x
      apply f.injective
      rw [MulEquiv.apply_symm_apply, hfg, MulEquiv.apply_symm_apply]
    · intro H hH x
      change f.symm x ∈ invariantLattice K H ↔ x ∈ invariantLattice K H
      simpa only [MulEquiv.apply_symm_apply] using (hfl H hH (f.symm x)).symm

/-- The actual underlying group of local unit isometries with explicit
stage-continuity data required in its membership predicate. -/
abbrev IsmGroup := ismSubgroup p K

theorem ism_indContinuous (f : IsmGroup p K) :
    IndContinuous p K f.1.toMonoidHom := f.2.1

theorem ism_inverse_indContinuous (f : IsmGroup p K) :
    IndContinuous p K f.1.symm.toMonoidHom := f.2.2.1

theorem ism_galoisEquivariant (f : IsmGroup p K) :
    GaloisEquivariant p K f.1 := f.2.2.2.1

theorem ism_preservesUnitLattices (f : IsmGroup p K) :
    PreservesUnitLattices p K f.1 := f.2.2.2.2

/-- The actual automorphisms act on the actual unit quotient. -/
instance ismAction : MulDistribMulAction (IsmGroup p K) (UnitsModTorsion p) where
  smul f x := f.1 x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one f := f.1.map_one
  smul_mul f x y := f.1.map_mul x y

/-- The resulting action commutes with the genuine Galois action. -/
theorem ism_smul_galois (f : IsmGroup p K) (σ : GK p K) (x : UnitsModTorsion p) :
    f • (σ • x) = σ • (f • x) :=
  ism_galoisEquivariant p K f σ x

/-- Every lattice required by Example 1.8(iv) is stable under every actual isometry. -/
theorem ism_smul_mem_lattice_iff (f : IsmGroup p K) (H : Subgroup (GK p K))
    (hH : IsOpen (H : Set (GK p K))) (x : UnitsModTorsion p) :
    f • x ∈ invariantLattice K H ↔ x ∈ invariantLattice K H :=
  ism_preservesUnitLattices p K f H hH x

/-- The action is faithful because these are actual automorphisms, not labels. -/
instance ismAction_faithful : FaithfulSMul (IsmGroup p K) (UnitsModTorsion p) where
  eq_of_smul_eq_smul h := by
    apply Subtype.ext
    apply MulEquiv.ext
    exact h

/-- Restriction to the actual invariant-unit image of an open subgroup. -/
def latticeRestriction (H : Subgroup (GK p K))
    (hH : IsOpen (H : Set (GK p K))) :
    IsmGroup p K →* MulAut (invariantLattice K H) where
  toFun f :=
    { toFun := fun x => ⟨f • x.1, (ism_smul_mem_lattice_iff p K f H hH x.1).mpr x.2⟩
      invFun := fun x =>
        ⟨f⁻¹ • x.1, (ism_smul_mem_lattice_iff p K f⁻¹ H hH x.1).mpr x.2⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul f x.1)
      right_inv := fun x => Subtype.ext (smul_inv_smul f x.1)
      map_mul' := fun x y => Subtype.ext (smul_mul' f x.1 y.1) }
  map_one' := by
    apply MulEquiv.ext
    intro x
    rfl
  map_mul' f g := by
    apply MulEquiv.ext
    intro x
    rfl

/-- No automorphism information is lost by retaining all of the source's lattices. -/
theorem latticeRestrictions_faithful {f g : IsmGroup p K}
    (h : ∀ (H : Subgroup (GK p K)) (hH : IsOpen (H : Set (GK p K))),
      latticeRestriction p K H hH f = latticeRestriction p K H hH g) : f = g := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  obtain ⟨E, y, rfl⟩ := quotient_covered p K x
  have hx : quotientEmbedding p K E y ∈ invariantLattice K E.1.fixingSubgroup := by
    rw [← stage_range_eq_invariantLattice]
    exact ⟨y, rfl⟩
  have he := congrArg (fun a : MulAut (invariantLattice K E.1.fixingSubgroup) =>
    (a ⟨quotientEmbedding p K E y, hx⟩).1)
    (h E.1.fixingSubgroup (stage_fixingSubgroup_open p K E))
  exact he

/-- On the actual unit quotient, the two native identifications have the same
entire family of lattice images precisely when their difference lies in Ism.
This is the native case of IUT II Definition 4.9(i)'s orbit description. -/
theorem same_lattice_images_iff (f g : MulAut (UnitsModTorsion p))
    (hfc : IndContinuous p K f.toMonoidHom)
    (hfi : IndContinuous p K f.symm.toMonoidHom)
    (hfg : GaloisEquivariant p K f)
    (hgc : IndContinuous p K g.toMonoidHom)
    (hgi : IndContinuous p K g.symm.toMonoidHom)
    (hgg : GaloisEquivariant p K g) :
    (∀ (H : Subgroup (GK p K)) (_ : IsOpen (H : Set (GK p K))),
      f '' (invariantLattice K H : Set _) = g '' (invariantLattice K H : Set _)) ↔
      g⁻¹ * f ∈ ismSubgroup p K := by
  have hge : GaloisEquivariant p K g.symm := by
    intro σ x
    apply g.injective
    rw [MulEquiv.apply_symm_apply, hgg, MulEquiv.apply_symm_apply]
  have hleft : IndContinuous p K (g⁻¹ * f).toMonoidHom :=
    indContinuous_comp p K hgi hfc
  have hright : IndContinuous p K (g⁻¹ * f).symm.toMonoidHom :=
    indContinuous_comp p K hfi hgc
  have hgal : GaloisEquivariant p K (g⁻¹ * f) := by
    intro σ x
    change g.symm (f (σ • x)) = σ • g.symm (f x)
    rw [hfg, hge]
  constructor
  · intro h
    refine ⟨hleft, hright, hgal, ?_⟩
    intro H hH x
    change g.symm (f x) ∈ invariantLattice K H ↔ x ∈ invariantLattice K H
    constructor
    · intro hx
      have hy : f x ∈ g '' (invariantLattice K H : Set _) :=
        ⟨g.symm (f x), hx, g.apply_symm_apply _⟩
      rw [← h H hH] at hy
      obtain ⟨y, hy, hfy⟩ := hy
      exact f.injective hfy ▸ hy
    · intro hx
      have hy : f x ∈ f '' (invariantLattice K H : Set _) := ⟨x, hx, rfl⟩
      rw [h H hH] at hy
      obtain ⟨y, hy, hgy⟩ := hy
      have he : g.symm (f x) = y := by rw [← hgy, g.symm_apply_apply]
      exact he ▸ hy
  · intro h H hH
    have hp := h.2.2.2 H hH
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g.symm (f x), (hp x).mpr hx, g.apply_symm_apply _⟩
    · rintro ⟨x, hx, rfl⟩
      have he : g.symm (f (f.symm (g x))) = x := by simp
      refine ⟨f.symm (g x), ?_, f.apply_symm_apply _⟩
      apply (hp (f.symm (g x))).mp
      change g.symm (f (f.symm (g x))) ∈ invariantLattice K H
      rwa [he]


/-- The stage factorizations used to express ind-continuity automatically
respect transitions after passage to a common target stage. This keeps the
coherence of the actual system, rather than choosing unrelated stage maps. -/
theorem stageFactorizations_compatible (f : UnitsModTorsion p →* UnitsModTorsion p)
    {E E' F F' L : FiniteExtension p K} (hEE' : E.1 ≤ E'.1)
    (hFL : F.1 ≤ L.1) (hF'L : F'.1 ≤ L.1)
    (g : StageQuotient p K E →* StageQuotient p K F)
    (g' : StageQuotient p K E' →* StageQuotient p K F')
    (hg : ∀ x, quotientEmbedding p K F (g x) = f (quotientEmbedding p K E x))
    (hg' : ∀ x, quotientEmbedding p K F' (g' x) = f (quotientEmbedding p K E' x))
    (x : StageQuotient p K E) :
    transition p K hFL (g x) =
      transition p K hF'L (g' (transition p K hEE' x)) := by
  apply quotientEmbedding_injective p K L
  rw [quotientEmbedding_transition, quotientEmbedding_transition,
    hg, hg', quotientEmbedding_transition]


end Iut.SourceFaithful.ActualLocalIsometries

