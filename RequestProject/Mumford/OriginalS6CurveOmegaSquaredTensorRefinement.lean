module

public import RequestProject.Mumford.OriginalS6LineFrameSquareSheafRefinement
public import RequestProject.Mumford.OriginalS6CartierNativeOmegaSquaredRefinementSquare

/-!
# G1.9: original curve omega² atlas restriction is the SAME squared sheaf map

Previous G1.9 files built the original omega² two-cover
refinement `originalOmegaSquaredLeftCurveRefinementSheaf`
and its independent b-right analogue as REAL sheaf
morphisms on the chart PRODUCT cocycles. They also proved
each has the right original Cartier f^# square.

The missing geometric statement was that these chartwise
restrictions are ACTUALLY the change of the SAME intrinsic
squared sheaf `omegaSquaredSheaf C`, whose canonical
presentation used by S6 is not merely its cocycle:

  omegaSquaredSheaf C = sheafTensor(omega_C,omega_C)
       -- sheafTensorIso(lineFrameIso)^-1 -->
        sheafTensor(Chart(a),Chart(a))
       -- chartTensorIso --> Chart(a²).

The new `originalLineFrameSquareChartIso_refinement`
proves exactly the required sheaf-tensor and chart-tensor
naturality on original line frames. Here it is specialized
for the two completely unrelated original affine atlases
a,b, and the actual intersection frames of each.

The resulting BONA FIDE sheaf-map equations are

  originalSquareChartIso(a).hom ; rho²_(a→left)
        = originalSquareChartIso(left).hom,
  originalSquareChartIso(b).hom ; rho²_(b→right)
        = originalSquareChartIso(right).hom.

Each rho² is the EXISTING original curve squared-chart
refinement morphism, not a replacement isomorphism chosen
from abstract Picard classes. The naturality is therefore
in the exact positive Q2 quotient direction required by
Mumford S6.

Next: map these two identities through original Cartier
E.ι and combine with the existing native
`originalOmegaSquaredLeft/RightCartierPullbackChart_square`
to identify the two actual H7 Cartier squared restriction
maps with the CANONICAL original S6 omega² atlas arrows.

NO Lean/Lake compilation or axiom audit; source candidate.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance curveSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

/-- The ORIGINAL sheaf-level S6 omega² chart model of a
genuine omega affine frame atlas: tensor the SAME original
lineFrameIso twice, and then invoke the genuine
sheafified chartTensorIso. No separate squared line is
selected. -/
noncomputable def originalCurveOmegaSquaredChartIso
    (c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    omegaSquaredSheaf C ≅
      chartModule c.U (productChartCocycle
        (lineFrameCocycle c.U c.A)
        (lineFrameCocycle c.U c.A)) :=
  originalLineFrameSquareChartIso c.U c.A c.cover

/-- The ORIGINAL curve a→left omega² refinement is precisely
a morphism of the SAME sheaf `omegaSquaredSheaf C`, in its
two actual frame presentations. This is the genuine sheaf
tensor/chart tensor naturality endpoint, not just a
square-transition or a determinant-class comparison. -/
theorem originalOmegaSquaredLeftCurveRefinement_presentation :
    (originalCurveOmegaSquaredChartIso C a).hom ≫
      originalOmegaSquaredLeftCurveRefinementSheaf C a b =
    (originalCurveOmegaSquaredChartIso C
      (twoAtlasLeftAffineFrames C a b)).hom := by
  exact originalLineFrameSquareChartIso_refinement
    a.U (twoAtlasOpens C a b)
    Prod.fst (fun ij => inf_le_left)
    a.A a.cover (twoAtlas_cover C a b)

/-- The independent original b→right omega² refinement
has the SAME intrinsic squared sheaf, now transported
through the actual independent b-frames restricted to the
original pairwise-intersection cover. -/
theorem originalOmegaSquaredRightCurveRefinement_presentation :
    (originalCurveOmegaSquaredChartIso C b).hom ≫
      originalOmegaSquaredRightCurveRefinementSheaf C a b =
    (originalCurveOmegaSquaredChartIso C
      (twoAtlasRightAffineFrames C a b)).hom := by
  exact originalLineFrameSquareChartIso_refinement
    b.U (twoAtlasOpens C a b)
    Prod.snd (fun ij => inf_le_right)
    b.A b.cover (twoAtlas_cover C a b)

end ArithCoh.Mumford.OriginalS6Divisor
