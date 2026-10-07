module

public import RequestProject.Archimedean.ComplexFibreAffinePoints
public import RequestProject.Archimedean.GlobalPointAffineTopology

/-!
# The actual complex fibre's global point topology

The existing `ComplexRationalPoint` subtype is unchanged. Its topology is
explicitly transported from the rigid genuine-point wrapper, and is used
only through local instances. The existing actual affine inclusion is an
open embedding and the actual affine images cover. No smoothness is needed
for this topology. No charted space, manifold, separation, countability, or
analytic compactness assertion is made here.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The rigid wrapper retains exactly the previously constructed complex rational points. -/
def complexRationalPointEquivGlobal :
    ComplexRationalPoint C σ ≃ GlobalSchemePoint (complexFibreMap C σ) where
  toFun := fun p => ⟨p⟩
  invFun := fun p => p.point
  left_inv := by intro p; rfl
  right_inv := by intro p; cases p; rfl

/-- The global analytic topology on the unchanged actual complex-rational-point subtype.
This is an explicit topology value, not a global subtype topology instance. -/
def complexRationalPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  TopologicalSpace.induced (complexRationalPointEquivGlobal C σ) inferInstance

/-- The actual point subtype is homeomorphic to the genuine-point wrapper. -/
def complexRationalPointHomeomorphGlobal :
    letI := complexRationalPointTopology C σ
    ComplexRationalPoint C σ ≃ₜ GlobalSchemePoint (complexFibreMap C σ) := by
  letI := complexRationalPointTopology C σ
  exact (complexRationalPointEquivGlobal C σ).toHomeomorphOfIsInducing
    (Topology.IsInducing.induced (complexRationalPointEquivGlobal C σ))

@[simp]
theorem complexRationalPointHomeomorphGlobal_apply_point (p : ComplexRationalPoint C σ) :
    (complexRationalPointHomeomorphGlobal C σ p).point = p := rfl

namespace ComplexFibreAffinePoint

variable (U : (complexFibre C σ).Opens)

/-- The homeomorphism agrees with the already-existing actual affine inclusion. -/
@[simp]
theorem homeomorphGlobal_toComplexRationalPoint (p : ComplexFibreAffinePoint C σ U) :
    complexRationalPointHomeomorphGlobal C σ (toComplexRationalPoint C σ U p) =
      AffineSchemePoint.toGlobalPoint (complexFibreMap C σ) U p := rfl

/-- The range of the accepted inclusion is precisely underlying membership in the open. -/
theorem mem_range_toComplexRationalPoint_iff (p : ComplexRationalPoint C σ) :
    p ∈ Set.range (toComplexRationalPoint C σ U) ↔ p.val default ∈ U := by
  constructor
  · rintro ⟨q, rfl⟩
    exact (q.1 default).property
  · intro hp
    obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem (complexFibreMap C σ) U
      p.val p.property hp
    exact ⟨q, Subtype.ext hq⟩

/-- The accepted actual affine inclusion is an open embedding for the explicit global topology. -/
theorem isOpenEmbedding_toComplexRationalPoint (hU : IsAffineOpen U) :
    letI := complexRationalPointTopology C σ
    IsOpenEmbedding (toComplexRationalPoint C σ U) := by
  letI := complexRationalPointTopology C σ
  exact (complexRationalPointHomeomorphGlobal C σ).symm.isOpenEmbedding.comp
    (AffineSchemePoint.isOpenEmbedding_toGlobalPoint (complexFibreMap C σ) hU)

/-- The actual affine inclusion is continuous for the explicit global topology. -/
theorem continuous_toComplexRationalPoint (hU : IsAffineOpen U) :
    letI := complexRationalPointTopology C σ
    Continuous (toComplexRationalPoint C σ U) := by
  letI := complexRationalPointTopology C σ
  exact (isOpenEmbedding_toComplexRationalPoint C σ U hU).continuous

/-- Every analytic-open subset of an actual affine point space has open global image. -/
theorem isOpenMap_toComplexRationalPoint (hU : IsAffineOpen U) :
    letI := complexRationalPointTopology C σ
    IsOpenMap (toComplexRationalPoint C σ U) := by
  letI := complexRationalPointTopology C σ
  exact (isOpenEmbedding_toComplexRationalPoint C σ U hU).isOpenMap

end ComplexFibreAffinePoint

/-- Every existing complex rational point is the image of an actual affine point. -/
theorem complexRationalPoint_exists_affine (p : ComplexRationalPoint C σ) :
    ∃ (U : (complexFibre C σ).affineOpens) (q : ComplexFibreAffinePoint C σ U.val),
      ComplexFibreAffinePoint.toComplexRationalPoint C σ U.val q = p := by
  obtain ⟨U, q, hq⟩ := GlobalSchemePoint.exists_affinePoint (complexFibreMap C σ)
    (complexRationalPointEquivGlobal C σ p)
  refine ⟨U, q, ?_⟩
  apply (complexRationalPointEquivGlobal C σ).injective
  exact hq

/-- Openness on the unchanged point subtype is tested on all actual affine opens. -/
theorem complexRationalPoint_isOpen_iff (S : Set (ComplexRationalPoint C σ)) :
    letI := complexRationalPointTopology C σ
    IsOpen S ↔ ∀ U : (complexFibre C σ).affineOpens,
      IsOpen (ComplexFibreAffinePoint.toComplexRationalPoint C σ U.val ⁻¹' S) := by
  letI := complexRationalPointTopology C σ
  rw [← (complexRationalPointHomeomorphGlobal C σ).symm.isOpen_preimage,
    GlobalSchemePoint.isOpen_iff]
  rfl

end ArithCoh.Archimedean
