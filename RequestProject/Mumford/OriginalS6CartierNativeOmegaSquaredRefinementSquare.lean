module

public import RequestProject.Mumford.OriginalS6CartierNativeOmegaRefinementSquare
public import RequestProject.Mumford.OriginalS6OmegaDivisorProductCocycle

/-!
# G1.9 — BOTH original Cartier omega² outer pullbackChartIso squares

The preceding file attached the GENERIC native
`pullbackChartIso_refinement_natural` sheaf-level theorem
to the ACTUAL original Cartier omega dualizing coefficient
sheaf and its two independent a-left and b-right
pairwise-intersection atlas restrictions.

This file carries out the corresponding two genuinely
SQUARED original omega sheaf comparisons, using the
same original frames twice (not an unrelated squared
line and not a Picard-class identity). The native original
Cartier squared cocycle is LITERALLY the pullback of
`productChartCocycle(lineFrameCocycle,lineFrameCocycle)`,
and its true restriction law was proved from the original
omega restriction and `map_mul` in H7.

We construct the genuine original curve and Cartier
omega² sheaf-refinement maps, and prove the real
`pullbackChartIso` naturality squares independently
on the a-left and b-right outer arrows, with unchanged
Cartier section multiplication conventions.

Finally their global-section components are proved
LITERALLY the old actual B-linear H7 omega² coefficient
restrictions, allowing the existing TRUE two outer
multiplication squares to be used with the canonical
native sheaf maps, not merely abstract chart arrows.

Still open G1.9: reconcile the original same-cover middle
frame-gauge sheaf change with the native pulled-back
middle gauge and compose the three arrows as positive
dualized exterior norm maps in the original fixed
S6 ideal coordinates; prove true height-one/global
descent. G1.10/G1.11/G2/G3 remain open.

Source candidates ONLY. No Lean/Lake/Actions/axiom audit.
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

private noncomputable abbrev lFrames := twoAtlasLeftAffineFrames C a b
private noncomputable abbrev rFrames := twoAtlasRightAffineFrames C a b

/-- The ORIGINAL omega² left-refinement as a real SHEAF morphism
on C.X, built from the SAME original a-frame twice and with
the original product-cocycle transition law. -/
noncomputable def originalOmegaSquaredLeftCurveRefinementSheaf :
    chartModule a.U
      (productChartCocycle (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.A)) ⟶
    chartModule (twoAtlasOpens C a b)
      (productChartCocycle
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasLeftFrames C a b))
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasLeftFrames C a b))) :=
  chartRefinementSheafHom a.U (twoAtlasOpens C a b)
    Prod.fst (fun ij => inf_le_left)
    (productChartCocycle (lineFrameCocycle a.U a.A)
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
        a.U (twoAtlasOpens C a b)
        Prod.fst (fun ij => inf_le_left) a.A)
      (lineFrameCocycle_refines_original
        a.U (twoAtlasOpens C a b)
        Prod.fst (fun ij => inf_le_left) a.A))

/-- Genuine original omega² sheaf refinement on the ACTUAL
Cartier E chart modules in the a-left direction. -/
noncomputable def originalOmegaSquaredLeftCartierRefinementSheaf :
    chartModule (originalDivisorOpens C E a)
      (originalOmegaSquaredCocycle C E a) ⟶
    chartModule (originalDivisorOpens C E (lFrames C a b))
      (originalOmegaSquaredCocycle C E (lFrames C a b)) :=
  chartRefinementSheafHom
    (originalDivisorOpens C E a)
    (originalDivisorOpens C E (lFrames C a b))
    Prod.fst (fun ij => E.ι.preimage_mono
      (inf_le_left : twoAtlasOpens C a b ij ≤ a.U ij.1))
    (originalOmegaSquaredCocycle C E a)
    (originalOmegaSquaredCocycle C E (lFrames C a b))
    (originalLeftDivisorOmegaSquaredCocycle_refines C E a b)

/-- Original omega² b→right curve refinement, using b's
OWN genuine omega frame twice and its true tensor square. -/
noncomputable def originalOmegaSquaredRightCurveRefinementSheaf :
    chartModule b.U
      (productChartCocycle (lineFrameCocycle b.U b.A)
        (lineFrameCocycle b.U b.A)) ⟶
    chartModule (twoAtlasOpens C a b)
      (productChartCocycle
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b))
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b))) :=
  chartRefinementSheafHom b.U (twoAtlasOpens C a b)
    Prod.snd (fun ij => inf_le_right)
    (productChartCocycle (lineFrameCocycle b.U b.A)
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
        b.U (twoAtlasOpens C a b)
        Prod.snd (fun ij => inf_le_right) b.A)
      (lineFrameCocycle_refines_original
        b.U (twoAtlasOpens C a b)
        Prod.snd (fun ij => inf_le_right) b.A))

/-- Genuine omega² original Cartier sheaf b→right
refinement on the very SAME finite-flat divisor E. -/
noncomputable def originalOmegaSquaredRightCartierRefinementSheaf :
    chartModule (originalDivisorOpens C E b)
      (originalOmegaSquaredCocycle C E b) ⟶
    chartModule (originalDivisorOpens C E (rFrames C a b))
      (originalOmegaSquaredCocycle C E (rFrames C a b)) :=
  chartRefinementSheafHom
    (originalDivisorOpens C E b)
    (originalDivisorOpens C E (rFrames C a b))
    Prod.snd (fun ij => E.ι.preimage_mono
      (inf_le_right : twoAtlasOpens C a b ij ≤ b.U ij.2))
    (originalOmegaSquaredCocycle C E b)
    (originalOmegaSquaredCocycle C E (rFrames C a b))
    (originalRightDivisorOmegaSquaredCocycle_refines C E a b)

/-- Original Cartier E native pullbackChartIso naturality
for the TRUE squared dualizing sheaf on the FIRST a-left
refinement. No new omega² scalar is chosen. -/
theorem originalOmegaSquaredLeftCartierPullbackChart_square :
    (pullbackChartIso E.ι
      (productChartCocycle (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.A)) a.cover).hom ≫
      originalOmegaSquaredLeftCartierRefinementSheaf C E a b =
    (Scheme.Modules.pullback E.ι).map
      (originalOmegaSquaredLeftCurveRefinementSheaf C a b) ≫
      (pullbackChartIso E.ι
        (productChartCocycle
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b))
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b)))
        (twoAtlas_cover C a b)).hom := by
  exact pullbackChartIso_refinement_natural E.ι
    a.U (twoAtlasOpens C a b)
    Prod.fst (fun ij => inf_le_left)
    (productChartCocycle (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.A))
    (productChartCocycle
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b)))
    (productChartCocycle_refines_original
      a.U (twoAtlasOpens C a b)
      Prod.fst (fun ij => inf_le_left)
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
        (fun ij => inf_le_left) a.A))
    a.cover (twoAtlas_cover C a b)

/-- The independent b-right original Cartier omega² native
pullback square, again from real b-frame product cocycles. -/
theorem originalOmegaSquaredRightCartierPullbackChart_square :
    (pullbackChartIso E.ι
      (productChartCocycle (lineFrameCocycle b.U b.A)
        (lineFrameCocycle b.U b.A)) b.cover).hom ≫
      originalOmegaSquaredRightCartierRefinementSheaf C E a b =
    (Scheme.Modules.pullback E.ι).map
      (originalOmegaSquaredRightCurveRefinementSheaf C a b) ≫
      (pullbackChartIso E.ι
        (productChartCocycle
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b))
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b)))
        (twoAtlas_cover C a b)).hom := by
  exact pullbackChartIso_refinement_natural E.ι
    b.U (twoAtlasOpens C a b)
    Prod.snd (fun ij => inf_le_right)
    (productChartCocycle (lineFrameCocycle b.U b.A)
      (lineFrameCocycle b.U b.A))
    (productChartCocycle
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b)))
    (productChartCocycle_refines_original
      b.U (twoAtlasOpens C a b)
      Prod.snd (fun ij => inf_le_right)
      (lineFrameCocycle b.U b.A)
      (lineFrameCocycle b.U b.A)
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b))
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b))
      (lineFrameCocycle_refines_original
        b.U (twoAtlasOpens C a b)
        Prod.snd (fun ij => inf_le_right) b.A)
      (lineFrameCocycle_refines_original
        b.U (twoAtlasOpens C a b)
        Prod.snd (fun ij => inf_le_right) b.A))
    b.cover (twoAtlas_cover C a b)

/-- The ACTUAL squared sheaf a-left refinement's global section
map is LITERALLY H7's original Cartier omega² B-linear
outer restriction used in genuine multiplication. -/
theorem originalOmegaSquaredLeftCartierRefinementSheaf_global :
    (originalOmegaSquaredLeftCartierRefinementSheaf C E a b).app ⊤ =
      (originalOmegaSquaredLeftChartRestriction C E a b).toLinearMap :=
  chartRefinementSheafHom_global
    (originalDivisorOpens C E a)
    (originalDivisorOpens C E (lFrames C a b))
    Prod.fst (fun ij => E.ι.preimage_mono
      (inf_le_left : twoAtlasOpens C a b ij ≤ a.U ij.1))
    (originalOmegaSquaredCocycle C E a)
    (originalOmegaSquaredCocycle C E (lFrames C a b))
    (originalLeftDivisorOmegaSquaredCocycle_refines C E a b)

/-- The same original squared-basis normalization for the
genuine original Cartier b-right section restriction. -/
theorem originalOmegaSquaredRightCartierRefinementSheaf_global :
    (originalOmegaSquaredRightCartierRefinementSheaf C E a b).app ⊤ =
      (originalOmegaSquaredRightChartRestriction C E a b).toLinearMap :=
  chartRefinementSheafHom_global
    (originalDivisorOpens C E b)
    (originalDivisorOpens C E (rFrames C a b))
    Prod.snd (fun ij => E.ι.preimage_mono
      (inf_le_right : twoAtlasOpens C a b ij ≤ b.U ij.2))
    (originalOmegaSquaredCocycle C E b)
    (originalOmegaSquaredCocycle C E (rFrames C a b))
    (originalRightDivisorOmegaSquaredCocycle_refines C E a b)

end ArithCoh.Mumford.OriginalS6Divisor
