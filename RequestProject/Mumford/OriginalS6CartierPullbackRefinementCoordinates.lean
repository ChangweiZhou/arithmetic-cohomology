module

public import RequestProject.Mumford.OriginalS6ChartPullbackRefinementNaturality
public import RequestProject.Mumford.OriginalS6OuterChartMultiplication

/-!
# G1.9 — actual original Cartier omega and omega² f^# refinement squares

The preceding theorem proves for ANY scheme morphism f:Y→X that
its genuine original structure-sheaf map on chart coordinates
commutes with REAL original chart cover refinement:

   refine_Y(f^# s) = f^#(refine_X s)

on every original open W, for the actual cocycle restrictions.

Here this is INSTANTIATED, with no new hypotheses, on the
original projective flat LCI arithmetic curve C, its ACTUAL
relative finite-flat Cartier divisor E, and two INDEPENDENT
original omega affine atlases a and b.

The four separate equations below are:
  (1) omega a -> left(a,b) under E.ι^#;
  (2) omega b -> right(a,b) under E.ι^#;
  (3) omega² a -> left(a,b) under E.ι^#;
  (4) omega² b -> right(a,b) under E.ι^#.

All four compare the SAME actual source sections under
`chartRefinementAt` on C with the actual target Cartesian
E-chart sections under `chartRefinementAt` on E, using
the original pulled-back cocycle, original omega frames,
and the original squared product cocycle. They are
elementwise equalities in true compatible chart modules,
not determinant/Picard assertions.

This finishes the ORIGINAL coefficient-level refinement /
pullback ring-map commutation, including squared multiplication
coefficients. The remaining needed identification is the
native `pullbackChartAdj` / `pullbackChartIso` frame-image
equation that realizes `chartPullbackCoordinates` as the
actual sheaf-pullback adjoint map. Only then can H7's
B-linear outer multiplication squares be transferred to
the true canonical original Cartier section atlas arrows.

Uncompiled source candidates, no Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

private noncomputable abbrev left := twoAtlasLeftAffineFrames C a b
private noncomputable abbrev right := twoAtlasRightAffineFrames C a b

/-- The ORIGINAL left omega restriction and the ACTUAL original
Cartier pullback structure-sheaf ring map commute on every
original chart section over every curve open W. -/
theorem originalLeftOmegaCartierCoordinateSquare
    (W : C.X.Opens)
    (s : ChartSec a.U (lineFrameCocycle a.U a.A) W) :
    chartRefinementAt
      (originalDivisorOpens C E a)
      (originalDivisorOpens C E (left C a b))
      Prod.fst
      (fun ij => E.ι.preimage_mono (inf_le_left :
        twoAtlasOpens C a b ij ≤ a.U ij.1))
      (originalOmegaCocycle C E a)
      (originalOmegaCocycle C E (left C a b))
      (originalLeftDivisorOmegaCocycle_refines C E a b)
      (E.ι ⁻¹ᵁ W)
      (chartPullbackCoordinates E.ι a.U
        (lineFrameCocycle a.U a.A) W s) =
    chartPullbackCoordinates E.ι
      (twoAtlasOpens C a b)
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b)) W
      (chartRefinementAt a.U (twoAtlasOpens C a b)
        Prod.fst (fun ij => inf_le_left)
        (lineFrameCocycle a.U a.A)
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasLeftFrames C a b))
        (lineFrameCocycle_refines_original a.U
          (twoAtlasOpens C a b) Prod.fst
          (fun ij => inf_le_left) a.A) W s) :=
  chartPullbackCoordinates_refinement E.ι
    a.U (twoAtlasOpens C a b)
    Prod.fst (fun ij => inf_le_left)
    (lineFrameCocycle a.U a.A)
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasLeftFrames C a b))
    (lineFrameCocycle_refines_original a.U
      (twoAtlasOpens C a b) Prod.fst
      (fun ij => inf_le_left) a.A) W s

/-- The SECOND original omega b→right refinement commutes
with the same original Cartier E.ι^# on all sections. -/
theorem originalRightOmegaCartierCoordinateSquare
    (W : C.X.Opens)
    (s : ChartSec b.U (lineFrameCocycle b.U b.A) W) :
    chartRefinementAt
      (originalDivisorOpens C E b)
      (originalDivisorOpens C E (right C a b))
      Prod.snd
      (fun ij => E.ι.preimage_mono (inf_le_right :
        twoAtlasOpens C a b ij ≤ b.U ij.2))
      (originalOmegaCocycle C E b)
      (originalOmegaCocycle C E (right C a b))
      (originalRightDivisorOmegaCocycle_refines C E a b)
      (E.ι ⁻¹ᵁ W)
      (chartPullbackCoordinates E.ι b.U
        (lineFrameCocycle b.U b.A) W s) =
    chartPullbackCoordinates E.ι
      (twoAtlasOpens C a b)
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b)) W
      (chartRefinementAt b.U (twoAtlasOpens C a b)
        Prod.snd (fun ij => inf_le_right)
        (lineFrameCocycle b.U b.A)
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b))
        (lineFrameCocycle_refines_original b.U
          (twoAtlasOpens C a b) Prod.snd
          (fun ij => inf_le_right) b.A) W s) :=
  chartPullbackCoordinates_refinement E.ι
    b.U (twoAtlasOpens C a b)
    Prod.snd (fun ij => inf_le_right)
    (lineFrameCocycle b.U b.A)
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasRightFrames C a b))
    (lineFrameCocycle_refines_original b.U
      (twoAtlasOpens C a b) Prod.snd
      (fun ij => inf_le_right) b.A) W s

/-- The original squared dualizing-sheaf coefficient cocycle
is the product of two ACTUAL first-omega cocycles.
This exact E-pullback square retains the squared gauge
and does not introduce an independent ω² presentation. -/
theorem originalLeftOmegaSquaredCartierCoordinateSquare
    (W : C.X.Opens)
    (s : ChartSec a.U
      (productChartCocycle (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.A)) W) :
    chartRefinementAt
      (originalDivisorOpens C E a)
      (originalDivisorOpens C E (left C a b))
      Prod.fst
      (fun ij => E.ι.preimage_mono (inf_le_left :
        twoAtlasOpens C a b ij ≤ a.U ij.1))
      (originalOmegaSquaredCocycle C E a)
      (originalOmegaSquaredCocycle C E (left C a b))
      (originalLeftDivisorOmegaSquaredCocycle_refines C E a b)
      (E.ι ⁻¹ᵁ W)
      (chartPullbackCoordinates E.ι a.U
        (productChartCocycle
          (lineFrameCocycle a.U a.A)
          (lineFrameCocycle a.U a.A)) W s) =
    chartPullbackCoordinates E.ι
      (twoAtlasOpens C a b)
      (productChartCocycle
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasLeftFrames C a b))
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasLeftFrames C a b))) W
      (chartRefinementAt a.U (twoAtlasOpens C a b)
        Prod.fst (fun ij => inf_le_left)
        (productChartCocycle
          (lineFrameCocycle a.U a.A)
          (lineFrameCocycle a.U a.A))
        (productChartCocycle
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b))
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b)))
        (productChartCocycle_refines_original
          a.U (twoAtlasOpens C a b) Prod.fst
          (fun ij => inf_le_left)
          (lineFrameCocycle a.U a.A)
          (lineFrameCocycle a.U a.A)
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b))
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b))
          (lineFrameCocycle_refines_original
            a.U (twoAtlasOpens C a b) Prod.fst
            (fun ij => inf_le_left) a.A)
          (lineFrameCocycle_refines_original
            a.U (twoAtlasOpens C a b) Prod.fst
            (fun ij => inf_le_left) a.A)) W s) := by
  exact chartPullbackCoordinates_refinement E.ι
    a.U (twoAtlasOpens C a b)
    Prod.fst (fun ij => inf_le_left)
    (productChartCocycle
      (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.A))
    (productChartCocycle
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b)))
    (productChartCocycle_refines_original
      a.U (twoAtlasOpens C a b) Prod.fst
      (fun ij => inf_le_left)
      (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.A)
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b))
      (lineFrameCocycle_refines_original
        a.U (twoAtlasOpens C a b) Prod.fst
        (fun ij => inf_le_left) a.A)
      (lineFrameCocycle_refines_original
        a.U (twoAtlasOpens C a b) Prod.fst
        (fun ij => inf_le_left) a.A)) W s

/-- The original b-right omega² square, likewise forced by
the same genuine b-frame twice, preserving the positive norm
orientation after later determinant transport. -/
theorem originalRightOmegaSquaredCartierCoordinateSquare
    (W : C.X.Opens)
    (s : ChartSec b.U
      (productChartCocycle (lineFrameCocycle b.U b.A)
        (lineFrameCocycle b.U b.A)) W) :
    chartRefinementAt
      (originalDivisorOpens C E b)
      (originalDivisorOpens C E (right C a b))
      Prod.snd
      (fun ij => E.ι.preimage_mono (inf_le_right :
        twoAtlasOpens C a b ij ≤ b.U ij.2))
      (originalOmegaSquaredCocycle C E b)
      (originalOmegaSquaredCocycle C E (right C a b))
      (originalRightDivisorOmegaSquaredCocycle_refines C E a b)
      (E.ι ⁻¹ᵁ W)
      (chartPullbackCoordinates E.ι b.U
        (productChartCocycle
          (lineFrameCocycle b.U b.A)
          (lineFrameCocycle b.U b.A)) W s) =
    chartPullbackCoordinates E.ι
      (twoAtlasOpens C a b)
      (productChartCocycle
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b))
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b))) W
      (chartRefinementAt b.U (twoAtlasOpens C a b)
        Prod.snd (fun ij => inf_le_right)
        (productChartCocycle
          (lineFrameCocycle b.U b.A)
          (lineFrameCocycle b.U b.A))
        (productChartCocycle
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b))
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b)))
        (productChartCocycle_refines_original
          b.U (twoAtlasOpens C a b) Prod.snd
          (fun ij => inf_le_right)
          (lineFrameCocycle b.U b.A)
          (lineFrameCocycle b.U b.A)
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b))
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b))
          (lineFrameCocycle_refines_original
            b.U (twoAtlasOpens C a b) Prod.snd
            (fun ij => inf_le_right) b.A)
          (lineFrameCocycle_refines_original
            b.U (twoAtlasOpens C a b) Prod.snd
            (fun ij => inf_le_right) b.A)) W s) := by
  exact chartPullbackCoordinates_refinement E.ι
    b.U (twoAtlasOpens C a b)
    Prod.snd (fun ij => inf_le_right)
    (productChartCocycle
      (lineFrameCocycle b.U b.A)
      (lineFrameCocycle b.U b.A))
    (productChartCocycle
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b)))
    (productChartCocycle_refines_original
      b.U (twoAtlasOpens C a b) Prod.snd
      (fun ij => inf_le_right)
      (lineFrameCocycle b.U b.A)
      (lineFrameCocycle b.U b.A)
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b))
      (lineFrameCocycle_refines_original
        b.U (twoAtlasOpens C a b) Prod.snd
        (fun ij => inf_le_right) b.A)
      (lineFrameCocycle_refines_original
        b.U (twoAtlasOpens C a b) Prod.snd
        (fun ij => inf_le_right) b.A)) W s

end ArithCoh.Mumford.OriginalS6Divisor
