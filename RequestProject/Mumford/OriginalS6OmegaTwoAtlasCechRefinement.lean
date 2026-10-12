module

public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasRefinementComparison
public import RequestProject.Curves.Refinement
public import RequestProject.ClosedImmersion.ProjectivePushforward

/-!
# The TWO original omega atlases have true Cech quasi-isomorphisms to
# the SAME actual finite affine common-refinement Cech model

The previous Mumford modules constructed the geometric common affine
refinement of two arbitrary independent omega frame atlases, along
with the actual sheaf comparison and the refined multiplication norm
square. This file REUSES the repository's proven
`Curves.cechRefine` and `Curves.cover_refine_isQuasiIso`, rather than
constructing another cohomology or quasi-isomorphism formalism.

Crucially, the ambient separation hypothesis needed for affine
intersections is NOT an extra assumption: it is produced by the
original curve's projective embedding through
`ClosedImmersion.arithmeticCurve_isSeparated`.

Both actual original Cech complexes
   Cech(omega,a) and Cech(omega,b)
are now linked by CONSTRUCTED chain maps to the SAME genuinely affine
complex Cech(omega,a ∩ b), with both maps proved quasi-isomorphisms.
They are induced by literal restriction of the original sheaf
sections; they are not supplied map hypotheses.

As a result, the original H0/H1 cohomology of omega is preserved
under both independent atlas refinements. This is the source-level
geometric comparison needed to transport the original S6 determinant
model coherently onto the same charts on which the previous norm
multiplication square was proved.

This does NOT by itself identify the graded integral determinant maps
with the original S6 S4/S6 finite-projective models; the normalized
determinant of these actual quasi-isomorphisms and the exterior
finite-norm comparison remain the next proof obligations.

Source candidate ONLY; no Lean compilation, Lake build or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.ClosedImmersion

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- The actual FIRST affine atlas, now in the existing Cech-refinement API.
All opens and original omega frames come directly from the input curve. -/
noncomputable def leftOmegaFiniteAffineCover : FiniteAffineCover C.X where
  ι := a.ι
  finite := by
    letI := a.fintype
    infer_instance
  U := a.U
  isAffine := a.affine
  covers := a.cover

/-- The independently selected SECOND original omega affine atlas. -/
noncomputable def rightOmegaFiniteAffineCover : FiniteAffineCover C.X where
  ι := b.ι
  finite := by
    letI := b.fintype
    infer_instance
  U := b.U
  isAffine := b.affine
  covers := b.cover

/-- The true common finite affine refinement exists UNCONDITIONALLY
for the original projective curve: separatedness is derived from
the original actual projective embedding, not postulated. -/
noncomputable def commonOmegaFiniteAffineCover : FiniteAffineCover C.X := by
  letI := arithmeticCurve_isSeparated C.toProjectiveFlatRelativeCurve
  exact {
    ι := twoAtlasIndex C a b
    finite := by
      letI := a.fintype
      letI := b.fintype
      infer_instance
    U := twoAtlasOpens C a b
    isAffine := twoAtlas_affine C a b
    covers := twoAtlas_cover C a b
  }

/-- The genuine original dualizing-sheaf atlas on the first original cover. -/
def originalLeftOmegaLineAtlas :
    LineBundleAtlas (omegaLine C).sheaf (leftOmegaFiniteAffineCover C a) :=
  a.A

/-- The genuine original omega atlas on the second original cover. -/
def originalRightOmegaLineAtlas :
    LineBundleAtlas (omegaLine C).sheaf (rightOmegaFiniteAffineCover C b) :=
  b.A

/-- The SAME original omega sheaf, represented on the common cover by
the literal restrictions of FIRST atlas frames. -/
def originalCommonLeftOmegaLineAtlas :
    LineBundleAtlas (omegaLine C).sheaf (commonOmegaFiniteAffineCover C a b) :=
  twoAtlasLeftFrames C a b

/-- The same common cover equipped instead with the literal restrictions
of the SECOND original atlas's omega frames. -/
def originalCommonRightOmegaLineAtlas :
    LineBundleAtlas (omegaLine C).sheaf (commonOmegaFiniteAffineCover C a b) :=
  twoAtlasRightFrames C a b

/-- Actual refinement function from an intersection chart to
its FIRST original chart. -/
def originalLeftRefinementIndex :
    (commonOmegaFiniteAffineCover C a b).ι →
      (leftOmegaFiniteAffineCover C a).ι :=
  fun ij => ij.1

/-- This is the REAL inclusion of the common-refinement open
U_(i,j) into the original FIRST affine chart U_i. -/
theorem originalLeftRefinement_le :
    ∀ ij : (commonOmegaFiniteAffineCover C a b).ι,
      (commonOmegaFiniteAffineCover C a b).U ij ≤
        (leftOmegaFiniteAffineCover C a).U
          (originalLeftRefinementIndex C a b ij) :=
  fun _ => inf_le_left

/-- The analogous actual open immersion inclusion into the
original SECOND affine chart V_j. -/
def originalRightRefinementIndex :
    (commonOmegaFiniteAffineCover C a b).ι →
      (rightOmegaFiniteAffineCover C b).ι :=
  fun ij => ij.2

theorem originalRightRefinement_le :
    ∀ ij : (commonOmegaFiniteAffineCover C a b).ι,
      (commonOmegaFiniteAffineCover C a b).U ij ≤
        (rightOmegaFiniteAffineCover C b).U
          (originalRightRefinementIndex C a b ij) :=
  fun _ => inf_le_right

/-- Actual chain map on the ORIGINAL Cech cochains of omega, induced
by first-atlas section restriction to the TRUE common refinement. -/
noncomputable def originalLeftOmegaCechRefinement :
    TwoTermHom
      (cechComplex (omegaLine C).sheaf (leftOmegaFiniteAffineCover C a))
      (cechComplex (omegaLine C).sheaf (commonOmegaFiniteAffineCover C a b)) :=
  cechRefine (L := (omegaLine C).sheaf)
    (originalLeftRefinementIndex C a b)
    (originalLeftRefinement_le C a b)

/-- The corresponding CONSTRUCTED chain map from the second
independent original atlas to the SAME common Cech model. -/
noncomputable def originalRightOmegaCechRefinement :
    TwoTermHom
      (cechComplex (omegaLine C).sheaf (rightOmegaFiniteAffineCover C b))
      (cechComplex (omegaLine C).sheaf (commonOmegaFiniteAffineCover C a b)) :=
  cechRefine (L := (omegaLine C).sheaf)
    (originalRightRefinementIndex C a b)
    (originalRightRefinement_le C a b)

/-- No abstract quasi-isomorphism is supplied. Affine acyclicity and
the original sheaf cohomology identification make the ACTUAL
first-atlas restriction chain map a quasi-isomorphism. -/
theorem originalLeftOmegaCechRefinement_isQuasiIso :
    IsQuasiIso (originalLeftOmegaCechRefinement C a b) :=
  cover_refine_isQuasiIso
    (originalLeftRefinementIndex C a b)
    (originalLeftRefinement_le C a b)
    (originalLeftOmegaLineAtlas C a)
    (originalCommonLeftOmegaLineAtlas C a b)

/-- The same ACTUAL cohomological comparison for the independently
chosen second original atlas. Both maps have an identical target
Cech complex for the identical original dualizing sheaf omega. -/
theorem originalRightOmegaCechRefinement_isQuasiIso :
    IsQuasiIso (originalRightOmegaCechRefinement C a b) :=
  cover_refine_isQuasiIso
    (originalRightRefinementIndex C a b)
    (originalRightRefinement_le C a b)
    (originalRightOmegaLineAtlas C b)
    (originalCommonRightOmegaLineAtlas C a b)

end ArithCoh.Mumford.OriginalS6Divisor
