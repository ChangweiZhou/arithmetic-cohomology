import ActualGaloisUnits
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The actual finite-extension system of local units modulo roots of unity

Sources: AbsTopIII §0 p.28 and Definition 3.1(i), pp.66–67;
IUT II Example 1.8(iv), pp.38–39, and Definition 4.9(i), p.154.

Every stage is the norm-one units in a finite intermediate extension of the
fixed actual algebraic closure. Its topology is inherited from the p-adic
norm, and its torsion quotient has the quotient topology. All finite stages,
their transition maps, and Galois transport are retained separately. In
particular no topology on the union is substituted for the system.

This file constructs the full finite-extension presentation. The source's
strict convention uses a countable cofinal sequence; a theorem furnishing
that sequence is not supplied here. Neither compactness of Ism nor the
group-theoretic reconstruction of these arithmetic data is asserted.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualLocalUnitSystem

open ActualGaloisUnits

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- All actual finite intermediate extensions of the given local field. -/
def FiniteExtension :=
  {E : IntermediateField K (PadicAlgCl p) // FiniteDimensional K E}

instance (E : FiniteExtension p K) : FiniteDimensional K E.1 := E.2

/-- Units at a stage, with the inherited p-adic topology, before quotienting. -/
abbrev StageUnits (E : FiniteExtension p K) := extensionUnits K E.1

/-- The stage's own roots-of-unity quotient, with its quotient topology. -/
abbrev StageQuotient (E : FiniteExtension p K) :=
  StageUnits p K E ⧸ CommGroup.torsion (StageUnits p K E)

/-- The canonical quotient map at the stage. -/
def stageQuotientMap (E : FiniteExtension p K) :
    StageUnits p K E →* StageQuotient p K E :=
  QuotientGroup.mk' _

/-- Inclusion of a stage's units into the actual closure units. -/
def unitEmbedding (E : FiniteExtension p K) : StageUnits p K E →* UnitsBar p :=
  (extensionUnits K E.1).subtype

theorem unitEmbedding_injective (E : FiniteExtension p K) :
    Function.Injective (unitEmbedding p K E) := Subtype.val_injective

theorem unitEmbedding_continuous (E : FiniteExtension p K) :
    Continuous (unitEmbedding p K E) := continuous_subtype_val

/-- The stage quotient's map to the actual global torsion quotient. -/
def quotientEmbedding (E : FiniteExtension p K) :
    StageQuotient p K E →* UnitsModTorsion p :=
  QuotientGroup.map _ _ (unitEmbedding p K E) (CommGroup.le_comap_torsion _)

@[simp] theorem quotientEmbedding_mk (E : FiniteExtension p K) (u : StageUnits p K E) :
    quotientEmbedding p K E (stageQuotientMap p K E u) =
      quotientMap p (unitEmbedding p K E u) := rfl

/-- No extra torsion is killed by embedding the finite-field unit quotient. -/
theorem torsion_comap_embedding (E : FiniteExtension p K) :
    (CommGroup.torsion (UnitsBar p)).comap (unitEmbedding p K E) =
      CommGroup.torsion (StageUnits p K E) := by
  ext u
  exact (unitEmbedding_injective p K E).isOfFinOrder_iff

theorem quotientEmbedding_injective (E : FiniteExtension p K) :
    Function.Injective (quotientEmbedding p K E) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [quotientEmbedding, QuotientGroup.ker_map, torsion_comap_embedding]
  exact QuotientGroup.map_mk'_self _

/-- Its image is exactly the previously constructed actual extension-unit image. -/
theorem quotientEmbedding_range (E : FiniteExtension p K) :
    (quotientEmbedding p K E).range = extensionLattice K E.1 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    induction y using QuotientGroup.induction_on with
    | H u => exact ⟨u.1, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨stageQuotientMap p K E ⟨u, hu⟩, rfl⟩

/-- Inclusion of actual units for an inclusion of finite intermediate fields. -/
def unitTransition {E F : FiniteExtension p K} (h : E.1 ≤ F.1) :
    StageUnits p K E →* StageUnits p K F where
  toFun u := ⟨u.1, h u.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem unitTransition_continuous {E F : FiniteExtension p K} (h : E.1 ≤ F.1) :
    Continuous (unitTransition p K h) :=
  continuous_subtype_val.subtype_mk _

/-- The actual continuous transition on torsion quotients. -/
def transition {E F : FiniteExtension p K} (h : E.1 ≤ F.1) :
    StageQuotient p K E →* StageQuotient p K F :=
  QuotientGroup.map _ _ (unitTransition p K h) (CommGroup.le_comap_torsion _)

theorem transition_continuous {E F : FiniteExtension p K} (h : E.1 ≤ F.1) :
    Continuous (transition p K h) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp (unitTransition_continuous p K h)

@[simp] theorem quotientEmbedding_transition {E F : FiniteExtension p K}
    (h : E.1 ≤ F.1) (x : StageQuotient p K E) :
    quotientEmbedding p K F (transition p K h x) = quotientEmbedding p K E x := by
  induction x using QuotientGroup.induction_on with
  | H u => rfl

@[simp] theorem transition_refl (E : FiniteExtension p K) (x : StageQuotient p K E) :
    transition p K (show E.1 ≤ E.1 from le_rfl) x = x := by
  induction x using QuotientGroup.induction_on with
  | H u => rfl

@[simp] theorem transition_comp {E F L : FiniteExtension p K}
    (hEF : E.1 ≤ F.1) (hFL : F.1 ≤ L.1) (x : StageQuotient p K E) :
    transition p K hFL (transition p K hEF x) =
      transition p K (hEF.trans hFL) x := by
  induction x using QuotientGroup.induction_on with
  | H u => rfl

theorem transition_injective {E F : FiniteExtension p K} (h : E.1 ≤ F.1) :
    Function.Injective (transition p K h) := by
  intro x y hxy
  apply quotientEmbedding_injective p K E
  simpa only [quotientEmbedding_transition] using congrArg (quotientEmbedding p K F) hxy

/-- The actual system is directed: the compositum is another finite stage. -/
theorem exists_common_stage (E F : FiniteExtension p K) :
    ∃ L : FiniteExtension p K, E.1 ≤ L.1 ∧ F.1 ≤ L.1 := by
  exact ⟨⟨E.1 ⊔ F.1, inferInstance⟩, le_sup_left, le_sup_right⟩

/-- Every closure unit belongs to a finite field, by adjoining that actual element. -/
theorem units_covered (u : UnitsBar p) :
    ∃ E : FiniteExtension p K, u ∈ extensionUnits K E.1 := by
  let x : PadicAlgCl p := ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)
  have hx : IsIntegral K x :=
    (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x).tower_top
  let E : FiniteExtension p K :=
    ⟨IntermediateField.adjoin K {x}, IntermediateField.adjoin.finiteDimensional hx⟩
  exact ⟨E, IntermediateField.mem_adjoin_simple_self K x⟩

/-- The stage quotient embeddings jointly cover the actual closure-unit quotient. -/
theorem quotient_covered (x : UnitsModTorsion p) :
    ∃ E : FiniteExtension p K, ∃ y : StageQuotient p K E,
      quotientEmbedding p K E y = x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    obtain ⟨E, hu⟩ := units_covered p K u
    exact ⟨E, stageQuotientMap p K E ⟨u, hu⟩, rfl⟩

/-- Equality on every actual finite stage determines the global map. -/
theorem ext_of_stages {M : Type*} {f g : UnitsModTorsion p → M}
    (h : ∀ E : FiniteExtension p K, ∀ x : StageQuotient p K E,
      f (quotientEmbedding p K E x) = g (quotientEmbedding p K E x)) : f = g := by
  funext x
  obtain ⟨E, y, rfl⟩ := quotient_covered p K x
  exact h E y

/-- Norm preservation gives continuity of the actual closure-field automorphism. -/
theorem galois_continuous (σ : GK p K) : Continuous (σ : PadicAlgCl p → PadicAlgCl p) := by
  have hi : Isometry (σ : PadicAlgCl p → PadicAlgCl p) := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [dist_eq_norm, ← map_sub, norm_galois K]
  exact hi.continuous

theorem units_galois_continuous (σ : GK p K) :
    Continuous (fun u : UnitsBar p => σ • u) := by
  apply Continuous.subtype_mk
  exact (Units.continuous_map (galois_continuous p K σ)).comp continuous_subtype_val

/-- Galois transport of the actual finite intermediate field. -/
def galoisStage (σ : GK p K) (E : FiniteExtension p K) : FiniteExtension p K :=
  ⟨E.1.map σ.toAlgHom, inferInstance⟩

/-- Transport of actual stage units, before the torsion quotient. -/
def unitGalois (σ : GK p K) (E : FiniteExtension p K) :
    StageUnits p K E →* StageUnits p K (galoisStage p K σ E) where
  toFun u := ⟨σ • u.1, (smul_mem_extensionUnits_iff K σ E.1 u.1).2 u.2⟩
  map_one' := by apply Subtype.ext; exact smul_one σ
  map_mul' u v := by apply Subtype.ext; exact smul_mul' σ u.1 v.1

theorem unitGalois_continuous (σ : GK p K) (E : FiniteExtension p K) :
    Continuous (unitGalois p K σ E) :=
  ((units_galois_continuous p K σ).comp continuous_subtype_val).subtype_mk _

/-- Continuous Galois transport of the stage quotient, with its quotient topology. -/
def quotientGalois (σ : GK p K) (E : FiniteExtension p K) :
    StageQuotient p K E →* StageQuotient p K (galoisStage p K σ E) :=
  QuotientGroup.map _ _ (unitGalois p K σ E) (CommGroup.le_comap_torsion _)

theorem quotientGalois_continuous (σ : GK p K) (E : FiniteExtension p K) :
    Continuous (quotientGalois p K σ E) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp (unitGalois_continuous p K σ E)

/-- Stagewise Galois transport induces the genuine previously constructed global action. -/
@[simp] theorem quotientEmbedding_galois (σ : GK p K) (E : FiniteExtension p K)
    (x : StageQuotient p K E) :
    quotientEmbedding p K (galoisStage p K σ E) (quotientGalois p K σ E x) =
      σ • quotientEmbedding p K E x := by
  induction x using QuotientGroup.induction_on with
  | H u => rfl

/-- The native norm-one shell of a finite intermediate field. -/
abbrev UnitShell (E : FiniteExtension p K) := {x : E.1 // ‖x‖ = 1}

/-- The actual field element of a norm-one shell is a stage unit. -/
def shellToStage (E : FiniteExtension p K) (x : UnitShell p K E) : StageUnits p K E :=
  ⟨⟨Units.mk0 (x.1 : PadicAlgCl p) (by
      intro h
      have hn := x.2
      change ‖(x.1 : PadicAlgCl p)‖ = 1 at hn
      rw [h, norm_zero] at hn
      exact zero_ne_one hn), x.2⟩, x.1.2⟩

theorem shellToStage_continuous (E : FiniteExtension p K) :
    Continuous (shellToStage p K E) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
  exact continuous_subtype_val.comp continuous_subtype_val

theorem shellToStage_surjective (E : FiniteExtension p K) :
    Function.Surjective (shellToStage p K E) := by
  intro u
  refine ⟨⟨⟨((u.1 : (PadicAlgCl p)ˣ) : PadicAlgCl p), u.2⟩, u.1.2⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rfl

/-- Finite p-adic field unit stages are genuinely compact in their norm topology. -/
instance stageUnits_compact [FiniteDimensional ℚ_[p] K] (E : FiniteExtension p K) :
    CompactSpace (StageUnits p K E) := by
  letI : FiniteDimensional ℚ_[p] E.1 := FiniteDimensional.trans ℚ_[p] K E.1
  letI : ProperSpace E.1 := FiniteDimensional.proper ℚ_[p] E.1
  have hc : IsCompact {x : E.1 | ‖x‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E.1) 1
  letI : CompactSpace (UnitShell p K E) := isCompact_iff_compactSpace.mp hc
  exact (shellToStage_surjective p K E).compactSpace (shellToStage_continuous p K E)

/-- The native stage quotients inherit compactness through their quotient topology. -/
instance stageQuotient_compact [FiniteDimensional ℚ_[p] K] (E : FiniteExtension p K) :
    CompactSpace (StageQuotient p K E) := inferInstance


/-- Every open subgroup of the actual Galois group has an actual finite fixed-field stage. -/
def openFixedStage (H : Subgroup (GK p K)) (hH : IsOpen (H : Set (GK p K))) :
    FiniteExtension p K := by
  refine ⟨IntermediateField.fixedField H, ?_⟩
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField
    (⟨H, H.isClosed_of_isOpen hH⟩ : ClosedSubgroup (GK p K))
  change IsOpen ((IntermediateField.fixedField H).fixingSubgroup : Set (GK p K))
  rw [hfix]
  exact hH

/-- The lattice specified for an open subgroup is exactly a finite-stage image. -/
theorem openFixedStage_range (H : Subgroup (GK p K))
    (hH : IsOpen (H : Set (GK p K))) :
    (quotientEmbedding p K (openFixedStage p K H hH)).range = invariantLattice K H := by
  rw [quotientEmbedding_range, invariantLattice_eq_extensionLattice_fixedField]
  rfl

/-- Conversely every finite-field stage has an open fixing subgroup. -/
theorem stage_fixingSubgroup_open (E : FiniteExtension p K) :
    IsOpen (E.1.fixingSubgroup : Set (GK p K)) :=
  (InfiniteGalois.isOpen_iff_finite E.1).mpr inferInstance

/-- The fixed field of that subgroup is the original actual intermediate field. -/
theorem stage_fixedField (E : FiniteExtension p K) :
    IntermediateField.fixedField E.1.fixingSubgroup = E.1 :=
  InfiniteGalois.fixedField_fixingSubgroup E.1

/-- Finite-stage images and the paper's open-subgroup lattices coincide exactly. -/
theorem stage_range_eq_invariantLattice (E : FiniteExtension p K) :
    (quotientEmbedding p K E).range = invariantLattice K E.1.fixingSubgroup := by
  rw [quotientEmbedding_range, invariantLattice_eq_extensionLattice_fixedField, stage_fixedField]


end Iut.SourceFaithful.ActualLocalUnitSystem

