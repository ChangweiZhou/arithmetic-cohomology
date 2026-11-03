module

public import RequestProject.Mumford.OriginalS6CartierNativeOmegaRefinementSquare
public import RequestProject.Mumford.OriginalS6CartierSheafRefinementFactor
public import RequestProject.Mumford.OriginalS6LineFrameRefinementSheafIdentity

/-!
# G1.9 — concrete original Cartier omega outer restrictions ARE canonical atlas arrows

This module closes the remaining SHEAF-ARROW IDENTIFICATION
for the ORIGINAL omega (not yet omega²):

The original E-divisor's canonical omega chart change from
an arbitrary atlas a to the a-framed true intersection cover
left(a,b) is EXACTLY the H7 original componentwise
restriction sheaf morphism:

   originalOmegaLeftCartierRefinementSheaf(C,E,a,b)
     = originalOmegaAtlasSheafChange(C,E,a,left(a,b)).hom.

And similarly from arbitrary b to the b-framed actual
right(a,b) intersection cover. Thus each H7 actual
B-linear section multiplication restriction is genuinely
the global-section component of the CANONICAL intrinsic
original Cartier atlas arrow, not a freestanding map.

The proof is noncircular and entirely geometric:

1. The `lineFrameRefinementSheafIdentity` identifies the
   true ORIGINAL curve refinement with its original
   intrinsic `lineFrameIso` presentation change.
2. The NATIVE `pullbackChartIso_refinement_natural`
   identifies the actual E-chart restriction through
   the original pullback functor.
3. The unchanged original
   `originalOmegaAtlasSheafChange_eq_pulledbackCurve`
   expresses the canonical E-chart arrow as the same
   pullback conjugation by the ORIGINAL two `pullbackChartIso`.
4. The inverse of the first native iso cancels to give the
   EXACT same original E SHEAF morphism.

This is a source-level proof of the actual omega OUTER map,
not an equality of isomorphism classes or determinant spans.
The omega² case still needs comparison with the genuine
`sheafTensorIso` and `chartTensorIso` used in the ORIGINAL
squared sheaf chart presentation. Merely having the product
cocycle's pullback naturality does NOT close that
tensor/presentation square.

After the squared case and middle gauge identification
one can derive true G1.9 positive norm naturality through the
already constructed original `extendedInsertion` and full
dual quotient norm map; then G1.10 global integral descent.

Uncompiled source candidate; no Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance curveSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

/-- FIRST: a→left is the REAL canonical original omega
Cartier SHEAF change, not only an abstract chart
restriction compatible with multiplication. -/
theorem originalOmegaLeftCartierRestriction_eq_atlasSheaf :
    originalOmegaLeftCartierRefinementSheaf C E a b =
      (originalOmegaAtlasSheafChange C E a
        (twoAtlasLeftAffineFrames C a b)).hom := by
  let d := twoAtlasLeftAffineFrames C a b
  let ψa := pullbackChartIso E.ι
    (lineFrameCocycle a.U a.A) a.cover
  let ψd := pullbackChartIso E.ι
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasLeftFrames C a b)) (twoAtlas_cover C a b)
  have hCurve :
      originalOmegaLeftCurveRefinementSheaf C a b =
        (originalCurveOmegaChangeIso C a d).hom := by
    exact chartRefinementSheafHom_lineFrameIso
      a.U (twoAtlasOpens C a b)
      Prod.fst (fun ij => inf_le_left) a.A
      a.cover (twoAtlas_cover C a b)
  have hNative := originalOmegaLeftCartierPullbackChart_square C E a b
  rw [hCurve] at hNative
  have hOriginal :=
    originalOmegaAtlasSheafChange_eq_pulledbackCurve C E a d
  calc
    originalOmegaLeftCartierRefinementSheaf C E a b =
      ψa.inv ≫
        (ψa.hom ≫ originalOmegaLeftCartierRefinementSheaf C E a b) := by
          simp [Category.assoc]
    _ = ψa.inv ≫
      ((Scheme.Modules.pullback E.ι).map
        (originalCurveOmegaChangeIso C a d).hom ≫ ψd.hom) := by
          rw [hNative]
    _ = (originalOmegaAtlasSheafChange C E a d).hom := by
          rw [hOriginal]
          simp [Category.assoc]

/-- SECOND: b→right is independently the SAME
canonical original omega Cartier atlas sheaf arrow,
rather than an unrelated comparison to its class. -/
theorem originalOmegaRightCartierRestriction_eq_atlasSheaf :
    originalOmegaRightCartierRefinementSheaf C E a b =
      (originalOmegaAtlasSheafChange C E b
        (twoAtlasRightAffineFrames C a b)).hom := by
  let d := twoAtlasRightAffineFrames C a b
  let ψb := pullbackChartIso E.ι
    (lineFrameCocycle b.U b.A) b.cover
  let ψd := pullbackChartIso E.ι
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasRightFrames C a b)) (twoAtlas_cover C a b)
  have hCurve :
      originalOmegaRightCurveRefinementSheaf C a b =
        (originalCurveOmegaChangeIso C b d).hom := by
    exact chartRefinementSheafHom_lineFrameIso
      b.U (twoAtlasOpens C a b)
      Prod.snd (fun ij => inf_le_right) b.A
      b.cover (twoAtlas_cover C a b)
  have hNative := originalOmegaRightCartierPullbackChart_square C E a b
  rw [hCurve] at hNative
  have hOriginal :=
    originalOmegaAtlasSheafChange_eq_pulledbackCurve C E b d
  calc
    originalOmegaRightCartierRefinementSheaf C E a b =
      ψb.inv ≫
        (ψb.hom ≫ originalOmegaRightCartierRefinementSheaf C E a b) := by
          simp [Category.assoc]
    _ = ψb.inv ≫
      ((Scheme.Modules.pullback E.ι).map
        (originalCurveOmegaChangeIso C b d).hom ≫ ψd.hom) := by
          rw [hNative]
    _ = (originalOmegaAtlasSheafChange C E b d).hom := by
          rw [hOriginal]
          simp [Category.assoc]

end ArithCoh.Mumford.OriginalS6Divisor
