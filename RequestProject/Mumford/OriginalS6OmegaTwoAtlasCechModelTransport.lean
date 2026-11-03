module

public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasCechRefinement

/-!
# Transport both ORIGINAL omega finite free Cech models to one real refinement

The previous file produced two actual omega-Cech chain maps
  Cech(omega,a) -> Cech(omega,a ∩ b),
  Cech(omega,b) -> Cech(omega,a ∩ b),
and proved each is a quasi-isomorphism by the project's existing
affine-cover refinement machinery.

The repository already provides `Curves.GeomModel.refine` to
compose an actual finite-free Cech model with a *constructed*
refinement quasi-isomorphism. This file instantiates that tool
twice for the ORIGINAL same omega sheaf, preserving the complete
two-term model, not just its rank or H0.

It then reuses the existing C9 model comparison to obtain the
actual H0/H1/H2 comparison equivalences between the two original
finite models ON THE SAME COMMON REFINEMENT. The original H1,
including integral torsion, is not discarded.

These are source-level candidates for the *cohomology comparison*
that will feed the canonical S6 determinant line. They do not
construct a graded determinant map between the ORIGINAL S6 chosen
finite projective models and the normalized local norm exterior
map; that final integral determinant transport remains open.
No Mumford isomorphism or arbitrary comparison scalar is assumed.

No Lean/Lake compilation, CI, or axiom audit was executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- Refine one ACTUAL finite-free two-term omega Cech model from the
first original affine cover onto the common refinement, by composing
with the genuine original section-restriction chain map. -/
noncomputable def originalLeftOmegaGeomModelRefine
    (M : GeomModel (omegaLine C).sheaf (leftOmegaFiniteAffineCover C a)) :
    GeomModel (omegaLine C).sheaf (commonOmegaFiniteAffineCover C a b) :=
  GeomModel.refine
    (originalLeftRefinementIndex C a b)
    (originalLeftRefinement_le C a b)
    (originalLeftOmegaLineAtlas C a)
    (originalCommonLeftOmegaLineAtlas C a b) M

/-- Do the SAME for an independent original finite-free omega model
on the second original affine cover. Both now map to the EXACT same
geometric Cech complex of the original omega sheaf. -/
noncomputable def originalRightOmegaGeomModelRefine
    (N : GeomModel (omegaLine C).sheaf (rightOmegaFiniteAffineCover C b)) :
    GeomModel (omegaLine C).sheaf (commonOmegaFiniteAffineCover C a b) :=
  GeomModel.refine
    (originalRightRefinementIndex C a b)
    (originalRightRefinement_le C a b)
    (originalRightOmegaLineAtlas C b)
    (originalCommonRightOmegaLineAtlas C a b) N

/-- Actual original finite-model cohomology comparison across TWO
different omega atlases, now built on the shared actual geometric
Cech complex. The full H1 torsion is retained by the two-term
quasi-isomorphism comparison, not discarded by a generic-fibre map.

This is an instance of already proved C9 after both actual
refinement chain maps have been constructed. -/
theorem originalOmegaTwoAtlasFiniteModelComparison
    (M : GeomModel (omegaLine C).sheaf (leftOmegaFiniteAffineCover C a))
    (N : GeomModel (omegaLine C).sheaf (rightOmegaFiniteAffineCover C b)) :
    Function.Bijective
        (FiniteFreeModel.cmpEquiv0
          (originalLeftOmegaGeomModelRefine C a b M)
          (originalRightOmegaGeomModelRefine C a b N)) ∧
    Function.Bijective
        (FiniteFreeModel.cmpEquiv1
          (originalLeftOmegaGeomModelRefine C a b M)
          (originalRightOmegaGeomModelRefine C a b N)) ∧
    Function.Bijective
        (FiniteFreeModel.cmpEquiv2
          (originalLeftOmegaGeomModelRefine C a b M)
          (originalRightOmegaGeomModelRefine C a b N)) := by
  exact arithCohomology_refine_independent
    (originalLeftRefinementIndex C a b)
    (originalLeftRefinement_le C a b)
    (originalLeftOmegaLineAtlas C a)
    (originalCommonLeftOmegaLineAtlas C a b)
    M (originalRightOmegaGeomModelRefine C a b N)

end ArithCoh.Mumford.OriginalS6Divisor
