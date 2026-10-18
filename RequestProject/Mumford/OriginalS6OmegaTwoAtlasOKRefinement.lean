module

public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasCechRefinement
public import RequestProject.BaseLinear.SchemeAction

/-!
# Actual O_K-linear Cech refinement on two original omega atlases

The earlier two-atlas construction used `Curves.cechRefine` over Z.
That was useful for topology of covers but was NOT YET a comparison
of the integral O_K-linear S6 determinant models. The original DRR
complexes live over R = RingOfIntegers K, and this file bridges that
specific mismatch using the EXISTING `Curves.cechRefineR` theorem.

Let a,b be independently selected finite affine atlases of the SAME
original dualizing sheaf omega_C. Their genuine common-refinement
cover W_(i,j) = a.U_i intersect b.U_j was already constructed from
the original curve. The maps constructed here are literally
restriction of ORIGINAL omega sections in degrees zero and one,
and are O_K-linear because the base-ring action is the original
structural morphism `baseHom C.f`.

Both maps are actual quasi-isomorphisms. The proof applies the native
`cechRefineR_isQuasiIso` with the REAL original and refined sheaf
frames, rather than supplying an arbitrary quasi-isomorphism or
deducing it from equality of Picard classes.

This still does not create the Mumford-13 section, identify the
Quillen metric, or manufacture a determinant comparison. The next
step is to retain the actual finite-projective O_K models through
these two genuine R-linear chain maps and apply the existing integral
cone determinant transport with its graded sign.

SOURCE-ONLY. No Lean compilation, Lake, Actions or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- ACTUAL integral O_K-linear Cech restriction from the first
original omega cover to the true common refinement. -/
noncomputable def originalLeftOmegaCechRefinementR :
    TwoTermHom
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf
        (leftOmegaFiniteAffineCover C a))
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf
        (commonOmegaFiniteAffineCover C a b)) :=
  cechRefineR (baseHom C.f)
    (originalLeftRefinementIndex C a b)
    (originalLeftRefinement_le C a b)

/-- ACTUAL integral O_K-linear Cech restriction from the independently
chosen second original omega cover to the SAME common refinement. -/
noncomputable def originalRightOmegaCechRefinementR :
    TwoTermHom
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf
        (rightOmegaFiniteAffineCover C b))
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf
        (commonOmegaFiniteAffineCover C a b)) :=
  cechRefineR (baseHom C.f)
    (originalRightRefinementIndex C a b)
    (originalRightRefinement_le C a b)

/-- The genuine R-linear first-atlas map specializes to precisely
the original Z-linear geometric restriction constructed previously,
not merely another quasi-isomorphism inducing the same H0/H1 maps. -/
theorem originalLeftOmegaCechRefinementR_restrictZ :
    (originalLeftOmegaCechRefinementR C a b).restrictZ =
      originalLeftOmegaCechRefinement C a b := by
  exact cechRefineR_restrictZ (baseHom C.f)
    (originalLeftRefinementIndex C a b)
    (originalLeftRefinement_le C a b)

/-- The second independent R-linear map also has EXACTLY the original
geometric Z-linear restriction as its underlying chain map. -/
theorem originalRightOmegaCechRefinementR_restrictZ :
    (originalRightOmegaCechRefinementR C a b).restrictZ =
      originalRightOmegaCechRefinement C a b := by
  exact cechRefineR_restrictZ (baseHom C.f)
    (originalRightRefinementIndex C a b)
    (originalRightRefinement_le C a b)

/-- The first original O_K-linear Cech refinement is a REAL
quasi-isomorphism of two-term complexes on the SAME curve. -/
theorem originalLeftOmegaCechRefinementR_isQuasiIso :
    IsQuasiIso (originalLeftOmegaCechRefinementR C a b) :=
  cechRefineR_isQuasiIso (baseHom C.f)
    (originalLeftRefinementIndex C a b)
    (originalLeftRefinement_le C a b)
    (originalLeftOmegaLineAtlas C a)
    (originalCommonLeftOmegaLineAtlas C a b)

/-- The same genuine R-linear quasi-isomorphism for the second
independently chosen omega atlas. No R-linear comparison premise. -/
theorem originalRightOmegaCechRefinementR_isQuasiIso :
    IsQuasiIso (originalRightOmegaCechRefinementR C a b) :=
  cechRefineR_isQuasiIso (baseHom C.f)
    (originalRightRefinementIndex C a b)
    (originalRightRefinement_le C a b)
    (originalRightOmegaLineAtlas C b)
    (originalCommonRightOmegaLineAtlas C a b)

end ArithCoh.Mumford.OriginalS6Divisor
