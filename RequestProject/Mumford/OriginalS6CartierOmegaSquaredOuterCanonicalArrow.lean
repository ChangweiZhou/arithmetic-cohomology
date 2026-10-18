module

public import RequestProject.Mumford.OriginalS6CurveOmegaSquaredTensorRefinement
public import RequestProject.Mumford.OriginalS6CartierNativeOmegaSquaredRefinementSquare
public import RequestProject.Mumford.OriginalS6DivisorAtlasChanges

/-!
# G1.9: BOTH original Cartier omega² outer restrictions ARE canonical S6 atlas arrows

The original S6 squared dualizing sheaf is NOT presented by a
freely chosen second line. Its original native chart iso is

   (E.ι)^* omegaSquared
       -- (E.ι)^* [sheafTensorIso(lineFrameIso^-1 twice);
                    chartTensorIso] -->
     (E.ι)^* Chart_C(omega-frame squared)
       -- original pullbackChartIso -->
     Chart_E(original squared cocycle).

Previous new modules independently proved, for BOTH original
outer pairwise-intersection refinements:

  (1) `originalOmegaSquaredLeft/RightCurveRefinement_presentation`:
      the true curve-level sheaf tensor/chart tensor diagram
      commutes for the EXACT original squared sheaf;
  (2) `originalOmegaSquaredLeft/RightCartierPullbackChart_square`:
      the NATIVE original Cartier pullbackChartIso commutes
      with the ACTUAL squared-chart refinement morphisms;
  (3) the global components of the resulting original E maps
      are exactly the H7 genuine B-linear squared coefficient
      restrictions, already proved to commute with multiplication
      of original omega chart sections.

Here we COMPOSE those two real sheaf squares, then cancel the
actual original restricted omega² chart iso. This proves, as
E-MODULE SHEAF MORPHISMS on the original Cartier divisor,

     rho_E(a→left(a,b),omega²)
       = originalOmegaSquaredAtlasSheafChange(a,left).hom,

     rho_E(b→right(a,b),omega²)
       = originalOmegaSquaredAtlasSheafChange(b,right).hom.

No Picard-class comparison, arbitrary norm morphism or free
generic scalar appears. These two equalities bridge the
H7 original CARTIER outer multiplication maps with the
exact canonical original squared-sheaf atlas arrows used
in the original S6 determinant data.

The remaining genuine G1.9 atlas task is the SAME-COVER
middle square: identify the native original E framed-gauge
map with the original canonical sheaf atlas arrow and its
squared analogue (or directly deduce the same intrinsic
section multiplication for all atlases). Afterward the H6
positive finite norm naturality on B_v, the exact G1.8 S6
delta-coordinate quotient transports and triple-overlap
gluing must be composed as actual integral LINEAR MAPS.
The global norm/Deligne and Mumford-13/metric endpoints
remain open.

Uncompiled Lean source only. No Lean/Lake/CI/axiom audit.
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

/-- **The first original Cartier omega² H7 outer restriction
is EXACTLY the canonical ORIGINAL S6 omega² atlas arrow**
a→left(a,b), using the same genuine sheafified tensor-square
presentation on the actual arithmetic Cartier divisor E.

Proof uses BOTH true sheaf-level squares: sheafTensorIso and
chartTensorIso naturality on the curve, and native
pullbackChartIso naturality along E.ι. No norm map premise. -/
theorem originalOmegaSquaredLeftCartierRestriction_eq_atlasSheaf :
    originalOmegaSquaredLeftCartierRefinementSheaf C E a b =
      (originalOmegaSquaredAtlasSheafChange C E a
        (twoAtlasLeftAffineFrames C a b)).hom := by
  let d := twoAtlasLeftAffineFrames C a b
  let Ψa := pullbackChartIso E.ι
    (productChartCocycle (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.A)) a.cover
  let Ψd := pullbackChartIso E.ι
    (productChartCocycle
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b)))
    (twoAtlas_cover C a b)
  have hCurve :=
    originalOmegaSquaredLeftCurveRefinement_presentation C a b
  have hPullback :=
    originalOmegaSquaredLeftCartierPullbackChart_square C E a b
  have hPresentation :
      (originalOmegaSquaredRestrictedChartIso C E a).hom ≫
        originalOmegaSquaredLeftCartierRefinementSheaf C E a b =
      (originalOmegaSquaredRestrictedChartIso C E d).hom := by
    change
      ((Scheme.Modules.pullback E.ι).map
        (originalCurveOmegaSquaredChartIso C a).hom ≫ Ψa.hom) ≫
          originalOmegaSquaredLeftCartierRefinementSheaf C E a b =
      (Scheme.Modules.pullback E.ι).map
        (originalCurveOmegaSquaredChartIso C d).hom ≫ Ψd.hom
    rw [Category.assoc, hPullback,
      ← Category.assoc, ← Functor.map_comp, hCurve]
  calc
    originalOmegaSquaredLeftCartierRefinementSheaf C E a b =
      (originalOmegaSquaredRestrictedChartIso C E a).inv ≫
        ((originalOmegaSquaredRestrictedChartIso C E a).hom ≫
          originalOmegaSquaredLeftCartierRefinementSheaf C E a b) := by
            simp [Category.assoc]
    _ = (originalOmegaSquaredRestrictedChartIso C E a).inv ≫
          (originalOmegaSquaredRestrictedChartIso C E d).hom := by
            rw [hPresentation]
    _ = (originalOmegaSquaredAtlasSheafChange C E a d).hom := rfl

/-- The SECOND genuinely independent b→right original Cartier
omega² chart restriction is likewise EXACTLY the canonical
original S6 squared-sheaf atlas arrow on the SAME actual E.

This closes the outer squared-arrow comparison as a source
candidate without inserting any independently chosen
Mumford line or global norm isomorphism. -/
theorem originalOmegaSquaredRightCartierRestriction_eq_atlasSheaf :
    originalOmegaSquaredRightCartierRefinementSheaf C E a b =
      (originalOmegaSquaredAtlasSheafChange C E b
        (twoAtlasRightAffineFrames C a b)).hom := by
  let d := twoAtlasRightAffineFrames C a b
  let Ψb := pullbackChartIso E.ι
    (productChartCocycle (lineFrameCocycle b.U b.A)
      (lineFrameCocycle b.U b.A)) b.cover
  let Ψd := pullbackChartIso E.ι
    (productChartCocycle
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b)))
    (twoAtlas_cover C a b)
  have hCurve :=
    originalOmegaSquaredRightCurveRefinement_presentation C a b
  have hPullback :=
    originalOmegaSquaredRightCartierPullbackChart_square C E a b
  have hPresentation :
      (originalOmegaSquaredRestrictedChartIso C E b).hom ≫
        originalOmegaSquaredRightCartierRefinementSheaf C E a b =
      (originalOmegaSquaredRestrictedChartIso C E d).hom := by
    change
      ((Scheme.Modules.pullback E.ι).map
        (originalCurveOmegaSquaredChartIso C b).hom ≫ Ψb.hom) ≫
          originalOmegaSquaredRightCartierRefinementSheaf C E a b =
      (Scheme.Modules.pullback E.ι).map
        (originalCurveOmegaSquaredChartIso C d).hom ≫ Ψd.hom
    rw [Category.assoc, hPullback,
      ← Category.assoc, ← Functor.map_comp, hCurve]
  calc
    originalOmegaSquaredRightCartierRefinementSheaf C E a b =
      (originalOmegaSquaredRestrictedChartIso C E b).inv ≫
        ((originalOmegaSquaredRestrictedChartIso C E b).hom ≫
          originalOmegaSquaredRightCartierRefinementSheaf C E a b) := by
            simp [Category.assoc]
    _ = (originalOmegaSquaredRestrictedChartIso C E b).inv ≫
          (originalOmegaSquaredRestrictedChartIso C E d).hom := by
            rw [hPresentation]
    _ = (originalOmegaSquaredAtlasSheafChange C E b d).hom := rfl

end ArithCoh.Mumford.OriginalS6Divisor
