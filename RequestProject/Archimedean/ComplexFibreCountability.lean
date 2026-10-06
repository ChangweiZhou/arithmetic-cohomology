module

public import RequestProject.Archimedean.ComplexFibrePointTopology
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Second countability of the actual complex-rational-point topology

An actual affine point space is homeomorphic to the zero locus of its finite
section-algebra presentation in a finite product of standard complex spaces.
Algebraic properness is used only to extract a finite affine cover of the
underlying scheme. Its images are analytic-open sets covering the unchanged
`ComplexRationalPoint` carrier, and the countable-open-cover theorem gives
second countability for the explicit analytic topology.

No smoothness assumption is needed. This does not identify the scheme
topology with the analytic point topology or assert analytic compactness,
Hausdorffness, forms, currents, or a harmonic or spectral construction.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual finite-presentation coordinates give second countability on an affine open. -/
theorem complexFibreAffinePoint_secondCountableTopology
    (U : (complexFibre C σ).Opens) (hU : IsAffineOpen U) :
    SecondCountableTopology (ComplexFibreAffinePoint C σ U) := by
  letI := affineSectionAlgebra (complexFibreMap C σ) U
  exact (complexFibreAffinePointHomeomorph C σ U hU).secondCountableTopology

/-- An affine point image has its second-countable subspace topology in the actual point space. -/
theorem complexFibreAffinePoint_range_secondCountableTopology
    (U : (complexFibre C σ).Opens) (hU : IsAffineOpen U) :
    letI := complexRationalPointTopology C σ
    SecondCountableTopology
      (Set.range (ComplexFibreAffinePoint.toComplexRationalPoint C σ U)) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreAffinePoint_secondCountableTopology C σ U hU
  have hOpen :=
    ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint C σ U hU
  exact hOpen.isEmbedding.toHomeomorph.symm.secondCountableTopology

/-- Algebraic properness supplies a literal finite cover by analytic-open affine point images. -/
theorem complexRationalPoint_exists_finite_affine_open_cover :
    letI := complexRationalPointTopology C σ
    ∃ s : Set (complexFibre C σ).affineOpens, s.Finite ∧
      (∀ U ∈ s,
        IsOpen (Set.range (ComplexFibreAffinePoint.toComplexRationalPoint C σ U.val))) ∧
      (⋃ U ∈ s,
        Set.range (ComplexFibreAffinePoint.toComplexRationalPoint C σ U.val)) = Set.univ := by
  letI := complexRationalPointTopology C σ
  haveI := complexFibreMap_isProper C σ
  letI : CompactSpace (complexFibre C σ) :=
    QuasiCompact.compactSpace_of_compactSpace (complexFibreMap C σ)
  obtain ⟨s, hs, hcover⟩ :=
    (isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens
      (X := complexFibre C σ) (U := Set.univ)).mp ⟨isCompact_univ, isOpen_univ⟩
  refine ⟨s, hs, ?_, ?_⟩
  · intro U _
    exact (ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint
      C σ U.val U.property).isOpen_range
  · apply Set.eq_univ_of_forall
    intro p
    have hp : p.val default ∈ ⋃ U ∈ s, (U : Set (complexFibre C σ)) := by
      rw [← hcover]
      exact Set.mem_univ _
    rcases Set.mem_iUnion.mp hp with ⟨U, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨hU, hp⟩
    exact Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨hU,
      (ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff C σ U.val p).mpr hp⟩⟩

/-- The unchanged actual complex-rational-point carrier is second countable for its analytic
topology, with no smoothness or other new geometric hypothesis. -/
theorem complexRationalPoint_secondCountableTopology :
    letI := complexRationalPointTopology C σ
    SecondCountableTopology (ComplexRationalPoint C σ) := by
  letI := complexRationalPointTopology C σ
  obtain ⟨s, hs, hopen, hcover⟩ :=
    complexRationalPoint_exists_finite_affine_open_cover C σ
  letI : Finite s := hs.to_subtype
  letI : Countable s := Finite.to_countable
  let U : s → Set (ComplexRationalPoint C σ) := fun i =>
    Set.range (ComplexFibreAffinePoint.toComplexRationalPoint C σ i.val.val)
  letI : ∀ i : s, SecondCountableTopology (U i) := fun i =>
    complexFibreAffinePoint_range_secondCountableTopology C σ i.val.val i.val.property
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
  · intro i
    exact hopen i.val i.property
  · simpa only [U, Set.iUnion_subtype] using hcover

end ArithCoh.Archimedean
