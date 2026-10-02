import RequestProject.Projective.ProjectiveCurveAdapter

/-!
# Canonical projective-curve adapter regression checks

This audit deliberately uses a plain import file: Lean 4.28 forbids
`#print axioms` commands in a file with a `module` header.

The accompanying adapter is intended to be installed as
`RequestProject.Projective.ProjectiveCurveAdapter`. These checks exercise
its actual base morphism, flatness, scheme-theoretic fibres, and properness from
the closed projective embedding. They make no cohomology-finiteness claim.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField

namespace ArithCoh.ProjectiveMergeAudit

variable {K : Type} [Field K] [NumberField K]
variable (C : Curves.ProjectiveFlatRelativeCurve K)

example : C.toProperFlatRelativeCurve.X = C.X := rfl

example : C.toProperFlatRelativeCurve.f = C.f := rfl

example : C.toProperFlatRelativeCurve.f =
    C.embedding ≫ Projective.structureMap (𝓞 K) C.dimension := C.overBase.symm

example : Flat C.toProperFlatRelativeCurve.f := C.flat

example (s : Spec (CommRingCat.of (𝓞 K))) :
    C.toProperFlatRelativeCurve.f.fiber s = C.f.fiber s := rfl

example (s : Spec (CommRingCat.of (𝓞 K))) :
    topologicalKrullDim (C.toProperFlatRelativeCurve.f.fiber s) = 1 := C.relDimOne s

/-- Regression: derive target properness directly from the embedding, without
using a properness field from either curve structure. -/
theorem adapter_proper_from_embedding : IsProper C.toProperFlatRelativeCurve.f := by
  haveI := C.closed
  haveI := Projective.structureMap_isProper (𝓞 K) C.dimension
  change IsProper C.f
  rw [← C.overBase]
  infer_instance

end ArithCoh.ProjectiveMergeAudit

#print axioms ArithCoh.Projective.structureMap_isProper
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.proper
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.toProperFlatRelativeCurve
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.toProperFlatRelativeCurve_X
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.toProperFlatRelativeCurve_f
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.toProperFlatRelativeCurve_overBase
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.toProperFlatRelativeCurve_fiber
#print axioms ArithCoh.ProjectiveMergeAudit.adapter_proper_from_embedding
