module

public import RequestProject.Mumford.OriginalS6LineFrameRefinementComparison
public import RequestProject.Mumford.OriginalOmegaFrameSectionTransport
public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasNormNaturality

/-!
# G1.9 — exact original omega curve atlas factorization via native sheaf frames

The preceding lemma `lineFrameRefinementSectionMap_intrinsic`
identifies the REAL refinement map of compatible chart sections
with the change of presentation induced by the same actual sheaf
F, for two original covers of one scheme.

We specialize this to the ORIGINAL arithmetic curve C and the
two INDEPENDENT original omega atlases a and b:

  a.U_i, a.A_i     and     b.U_j, b.A_j.

Their common refinement is the ACTUAL intersection open
  W_(i,j) = a.U_i ∩ b.U_j.
Its two frame families are the restrictions a.A_i|W_(i,j)
and b.A_j|W_(i,j), respectively.

The true a→left and b→right comparison maps are proved to
equal the original `lineFrameIso` presentations of the SAME
dualizing sheaf. We then identify the MIDDLE left→right map
with the INVERSE of the native original frame-gauge map
`originalFrameChartSectionEquiv` — no independently chosen
gauge or scalar.

The full original-curve a→b chart section equivalence factors
EXACTLY as

    a → left(a,b) → right(a,b) → b,

the actual two outer refinement maps plus the inverse of the
forced original frame gauge. This is an equality of real
Γ(C.X,O)-linear maps, including all transition coefficients.

The original Cartier E has its own `pullbackChartIso` in the
definitions of the original S6 coefficient modules. To transport
this curve-level identity to the specific original divisor
`originalOmegaAtlasSectionChange` and its squared analogue,
one must still prove naturality of THAT pullback chart
identification with respect to the above frame refinement.
It is not claimed or assumed here. In particular the local
positive norm gluing G1.9 remains open.

All declarations are uncompiled source candidates; no
Lean/Lake/CI/Actions or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Mumford.OriginalFrameSquare

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance curveSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

/-- Real ORIGINAL curve omega chart-section restriction, from
the arbitrary a atlas to its literal pairwise-intersection
left-frame presentation of the SAME original omega sheaf. -/
noncomputable def originalCurveOmegaLeftRefinement :
    ChartSec a.U (lineFrameCocycle a.U a.A) ⊤
      ≃ₗ[Γ(C.X, ⊤)]
    ChartSec (twoAtlasOpens C a b)
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b)) ⊤ :=
  lineFrameRefinementEquiv
    a.U (twoAtlasOpens C a b)
    Prod.fst (fun ij => inf_le_left) a.A
    a.cover (twoAtlas_cover C a b)

/-- Real independent b-atlas refinement, again an actual
linear equivalence obtained from restriction rather than
postulated by equal geometric ranks. -/
noncomputable def originalCurveOmegaRightRefinement :
    ChartSec b.U (lineFrameCocycle b.U b.A) ⊤
      ≃ₗ[Γ(C.X, ⊤)]
    ChartSec (twoAtlasOpens C a b)
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b)) ⊤ :=
  lineFrameRefinementEquiv
    b.U (twoAtlasOpens C a b)
    Prod.snd (fun ij => inf_le_right) b.A
    b.cover (twoAtlas_cover C a b)

/-- The ORIGINAL curve a→left restriction is the identity
on the SAME omega sheaf in its two genuine lineFrameIso
presentations, with all section coefficients unchanged. -/
theorem originalCurveOmegaLeftRefinement_eq_intrinsic :
    originalCurveOmegaLeftRefinement C a b =
      (appLinearEquiv (lineFrameIso a.U a.A a.cover) ⊤).trans
        (appLinearEquiv
          (lineFrameIso (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b) (twoAtlas_cover C a b)) ⊤).symm := by
  apply LinearEquiv.ext
  intro x
  exact LinearMap.congr_fun
    (lineFrameRefinementSectionMap_eq_intrinsic
      a.U (twoAtlasOpens C a b)
      Prod.fst (fun ij => inf_le_left) a.A
      a.cover (twoAtlas_cover C a b)) x

/-- The analogous independent b→right restriction is literally
the original sheaf identity, in the true b and right frame
presentations. -/
theorem originalCurveOmegaRightRefinement_eq_intrinsic :
    originalCurveOmegaRightRefinement C a b =
      (appLinearEquiv (lineFrameIso b.U b.A b.cover) ⊤).trans
        (appLinearEquiv
          (lineFrameIso (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b) (twoAtlas_cover C a b)) ⊤).symm := by
  apply LinearEquiv.ext
  intro x
  exact LinearMap.congr_fun
    (lineFrameRefinementSectionMap_eq_intrinsic
      b.U (twoAtlasOpens C a b)
      Prod.snd (fun ij => inf_le_right) b.A
      b.cover (twoAtlas_cover C a b)) x

/-- The ACTUAL original frame gauge on the mixed cover
(right frames → left frames) is EXACTLY the sheaf-defined
change of coordinates through the SAME original omega sheaf.
It is the native old frame gauge, not an independently chosen
atlas-change equivalence. -/
theorem originalCurveOmegaMixedGauge_eq_intrinsic :
    originalFrameChartSectionEquiv (twoAtlasOpens C a b)
      (twoAtlasLeftFrames C a b)
      (twoAtlasRightFrames C a b)
      (twoAtlas_cover C a b) ⊤ =
        (appLinearEquiv
          (lineFrameIso (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b) (twoAtlas_cover C a b)) ⊤).trans
        (appLinearEquiv
          (lineFrameIso (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b) (twoAtlas_cover C a b)) ⊤).symm := by
  apply LinearEquiv.ext
  intro x
  change
    ((lineFrameIso (twoAtlasOpens C a b)
      (twoAtlasRightFrames C a b) (twoAtlas_cover C a b)).hom ≫
      (lineFrameIso (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b) (twoAtlas_cover C a b)).inv).app ⊤ x =
      (lineFrameIso (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b) (twoAtlas_cover C a b)).inv.app ⊤
        ((lineFrameIso (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b) (twoAtlas_cover C a b)).hom.app ⊤ x)
  rw [Scheme.Modules.Hom.comp_app]
  rfl

/-- The unrefined original omega a→b sheaf section change,
built ONLY from the two original genuine frame presentations. -/
noncomputable def originalCurveOmegaAtlasSectionChange :
    ChartSec a.U (lineFrameCocycle a.U a.A) ⊤
      ≃ₗ[Γ(C.X, ⊤)]
    ChartSec b.U (lineFrameCocycle b.U b.A) ⊤ :=
  (appLinearEquiv (lineFrameIso a.U a.A a.cover) ⊤).trans
    (appLinearEquiv (lineFrameIso b.U b.A b.cover) ⊤).symm

/-- **The actual original-curve three-arrow factorization**:
a→left via literal original restriction, left→right via inverse
of the TRUE framed gauge, right→b via inverse of literal
original restriction. This equality keeps every genuine section
coordinate and is not a Picard-class or determinant identity.

The unresolved Cartier E naturality square is precisely the
pullback of THIS verified-at-source comparison, not an
arbitrary postulated multiplication equality. -/
theorem originalCurveOmegaAtlasSectionChange_threeArrow :
    ((originalCurveOmegaLeftRefinement C a b).trans
      (originalFrameChartSectionEquiv (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b)
        (twoAtlasRightFrames C a b)
        (twoAtlas_cover C a b) ⊤).symm).trans
      (originalCurveOmegaRightRefinement C a b).symm =
    originalCurveOmegaAtlasSectionChange C a b := by
  rw [originalCurveOmegaLeftRefinement_eq_intrinsic,
    originalCurveOmegaRightRefinement_eq_intrinsic,
    originalCurveOmegaMixedGauge_eq_intrinsic]
  simp only [LinearEquiv.symm_trans_apply,
    LinearEquiv.trans_assoc, LinearEquiv.trans_symm,
    LinearEquiv.symm_trans]
  rfl

end ArithCoh.Mumford.OriginalS6Divisor
