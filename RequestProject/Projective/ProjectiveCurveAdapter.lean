module

public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.Curves.RelativeCurve

/-!
# The canonical projective-curve to proper-curve adapter

Properness is derived from the actual closed embedding into the canonical
`ArithCoh.Projective.space` and its proper structure map. The source structure
has no properness field. The total space, morphism to the same `Spec (𝓞 K)`,
flatness and scheme-theoretic fibre dimensions are copied without transport.
There are no additional geometric definitions or cohomology-finiteness claims.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField

namespace ArithCoh.Curves.ProjectiveFlatRelativeCurve
variable {K : Type} [Field K] [NumberField K]

/-- Forget the projective embedding after deriving properness from it.

`C.proper` is the theorem in `Round4E.ProjectiveCurve`: it installs `C.closed`
and `Projective.structureMap_isProper` and rewrites by `C.overBase`. It is not a
field or an additional hypothesis of `ProjectiveFlatRelativeCurve`. -/
def toProperFlatRelativeCurve (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) :
    ArithCoh.Curves.ProperFlatRelativeCurve K where
  X := C.X
  f := C.f
  proper := C.proper
  flat := C.flat
  relDimOne := C.relDimOne

@[simp] lemma toProperFlatRelativeCurve_X
    (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) :
    C.toProperFlatRelativeCurve.X = C.X := rfl

@[simp] lemma toProperFlatRelativeCurve_f
    (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) :
    C.toProperFlatRelativeCurve.f = C.f := rfl

/-- The unchanged morphism retains the actual projective factorisation. -/
lemma toProperFlatRelativeCurve_overBase
    (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) :
    C.embedding ≫ ArithCoh.Projective.structureMap (𝓞 K) C.dimension =
      C.toProperFlatRelativeCurve.f := C.overBase

/-- Each scheme-theoretic fibre is unchanged, not merely isomorphic. -/
@[simp] lemma toProperFlatRelativeCurve_fiber
    (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K)
    (s : Spec (CommRingCat.of (𝓞 K))) :
    C.toProperFlatRelativeCurve.f.fiber s = C.f.fiber s := rfl

end ArithCoh.Curves.ProjectiveFlatRelativeCurve
