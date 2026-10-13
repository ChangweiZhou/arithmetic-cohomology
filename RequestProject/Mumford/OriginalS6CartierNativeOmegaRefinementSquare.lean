module

public import RequestProject.Mumford.OriginalS6NativePullbackChartRefinementSquare
public import RequestProject.Mumford.OriginalS6OuterChartMultiplication
public import RequestProject.Mumford.OriginalS6CartierSheafRefinementFactor

/-!
# G1.9 — original Cartier E omega native sheaf-refinement squares

The previous generic theorem
`pullbackChartIso_refinement_natural` proved the ACTUAL
native sheafification/pullback square for REAL chart cover
refinements, using the true adjunction and f^# coefficient map.

This file instantiates the theorem on the SAME original
finite-flat effective Cartier divisor E of the original
projective-flat LCI arithmetic curve C for BOTH independent
original omega affine atlases a and b.

The left/right curve refinement morphisms are the genuine
`chartRefinementSheafHom` maps on the original omega sheaf:
  a→left(a,b), b→right(a,b).
Their pullbacks to E are the genuine original
`chartRefinementSheafHom` between the ACTUAL Cartier chart
modules, with no selected scalar.

Both ORIGINAL Cartier squares now commute as equalities of
morphisms of O_E-module sheaves:

  pullbackChartIso(a);rho_E(a→left)
    = E^*rho_C(a→left);pullbackChartIso(left),

and independently for b→right.

The TRUE global section components of these E morphisms are
IDENTICAL to the H7 concrete
`originalOmegaLeftChartRestriction` and
`originalOmegaRightChartRestriction` used in the real
B-linear multiplication squares — not separately supplied
atlas maps. Hence the original E outer multiplications can
now be transported through the canonical pullback chart isos
once the original-curve middle frame-gauge is reconciled.

The same statement for the actual omega² product cocycle is
the next module. Localized positive norm gluing, Mumford-13
and metric comparisons are not claimed.

Source-only candidates, no Lean/Lake/CI/axiom audit.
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

/-- The actual ORIGINAL curve omega SHEAF morphism restricting
the first atlas a to the a-framed genuine pairwise intersection. -/
noncomputable def originalOmegaLeftCurveRefinementSheaf :
    chartModule a.U (lineFrameCocycle a.U a.A) ⟶
    chartModule (twoAtlasOpens C a b)
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasLeftFrames C a b)) :=
  chartRefinementSheafHom a.U (twoAtlasOpens C a b)
    Prod.fst (fun ij => inf_le_left)
    (lineFrameCocycle a.U a.A)
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasLeftFrames C a b))
    (lineFrameCocycle_refines_original a.U (twoAtlasOpens C a b)
      Prod.fst (fun ij => inf_le_left) a.A)

/-- The corresponding genuine CARTIER E sheaf morphism
on the original pulled-back a and left omega charts. -/
noncomputable def originalOmegaLeftCartierRefinementSheaf :
    chartModule (originalDivisorOpens C E a)
      (originalOmegaCocycle C E a) ⟶
    chartModule (originalDivisorOpens C E (lFrames C a b))
      (originalOmegaCocycle C E (lFrames C a b)) :=
  chartRefinementSheafHom
    (originalDivisorOpens C E a)
    (originalDivisorOpens C E (lFrames C a b))
    Prod.fst (fun ij => E.ι.preimage_mono
      (inf_le_left : twoAtlasOpens C a b ij ≤ a.U ij.1))
    (originalOmegaCocycle C E a)
    (originalOmegaCocycle C E (lFrames C a b))
    (originalLeftDivisorOmegaCocycle_refines C E a b)

/-- The second arbitrary original omega atlas b also has its
actual curve-level b→right sheaf morphism, not a class map. -/
noncomputable def originalOmegaRightCurveRefinementSheaf :
    chartModule b.U (lineFrameCocycle b.U b.A) ⟶
    chartModule (twoAtlasOpens C a b)
      (lineFrameCocycle (twoAtlasOpens C a b)
        (twoAtlasRightFrames C a b)) :=
  chartRefinementSheafHom b.U (twoAtlasOpens C a b)
    Prod.snd (fun ij => inf_le_right)
    (lineFrameCocycle b.U b.A)
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasRightFrames C a b))
    (lineFrameCocycle_refines_original b.U (twoAtlasOpens C a b)
      Prod.snd (fun ij => inf_le_right) b.A)

/-- Real E-divisor b→right chart-sheaf refinement; the
source and target remain the ORIGINAL dualizing coefficient
sheaf in its two true chart-coordinate systems. -/
noncomputable def originalOmegaRightCartierRefinementSheaf :
    chartModule (originalDivisorOpens C E b)
      (originalOmegaCocycle C E b) ⟶
    chartModule (originalDivisorOpens C E (rFrames C a b))
      (originalOmegaCocycle C E (rFrames C a b)) :=
  chartRefinementSheafHom
    (originalDivisorOpens C E b)
    (originalDivisorOpens C E (rFrames C a b))
    Prod.snd (fun ij => E.ι.preimage_mono
      (inf_le_right : twoAtlasOpens C a b ij ≤ b.U ij.2))
    (originalOmegaCocycle C E b)
    (originalOmegaCocycle C E (rFrames C a b))
    (originalRightDivisorOmegaCocycle_refines C E a b)

/-- **TRUE original Cartier LEFT refinement sheaf naturality.**
This is an equality of maps of O_E-modules, obtained from
the native pullbackChartIso theorem for the actual
original omega cocycles and the ACTUAL E.ι morphism. -/
theorem originalOmegaLeftCartierPullbackChart_square :
    (pullbackChartIso E.ι
        (lineFrameCocycle a.U a.A) a.cover).hom ≫
      originalOmegaLeftCartierRefinementSheaf C E a b =
    (Scheme.Modules.pullback E.ι).map
      (originalOmegaLeftCurveRefinementSheaf C E a b) ≫
      (pullbackChartIso E.ι
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasLeftFrames C a b))
        (twoAtlas_cover C a b)).hom := by
  exact pullbackChartIso_refinement_natural E.ι
    a.U (twoAtlasOpens C a b)
    Prod.fst (fun ij => inf_le_left)
    (lineFrameCocycle a.U a.A)
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasLeftFrames C a b))
    (lineFrameCocycle_refines_original a.U (twoAtlasOpens C a b)
      Prod.fst (fun ij => inf_le_left) a.A)
    a.cover (twoAtlas_cover C a b)

/-- **TRUE original Cartier RIGHT refinement sheaf naturality**,
independent of the first original a-frames. -/
theorem originalOmegaRightCartierPullbackChart_square :
    (pullbackChartIso E.ι
        (lineFrameCocycle b.U b.A) b.cover).hom ≫
      originalOmegaRightCartierRefinementSheaf C E a b =
    (Scheme.Modules.pullback E.ι).map
      (originalOmegaRightCurveRefinementSheaf C E a b) ≫
      (pullbackChartIso E.ι
        (lineFrameCocycle (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b))
        (twoAtlas_cover C a b)).hom := by
  exact pullbackChartIso_refinement_natural E.ι
    b.U (twoAtlasOpens C a b)
    Prod.snd (fun ij => inf_le_right)
    (lineFrameCocycle b.U b.A)
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasRightFrames C a b))
    (lineFrameCocycle_refines_original b.U (twoAtlasOpens C a b)
      Prod.snd (fun ij => inf_le_right) b.A)
    b.cover (twoAtlas_cover C a b)

/-- The actual E-left sheaf refinement is LITERALLY the
same B-linear original chart restriction that the genuine
H7 multiplication theorem already uses. -/
theorem originalOmegaLeftCartierRefinementSheaf_global :
    (originalOmegaLeftCartierRefinementSheaf C E a b).app ⊤ =
      (originalOmegaLeftChartRestriction C E a b).toLinearMap := by
  exact chartRefinementSheafHom_global
    (originalDivisorOpens C E a)
    (originalDivisorOpens C E (lFrames C a b))
    Prod.fst (fun ij => E.ι.preimage_mono
      (inf_le_left : twoAtlasOpens C a b ij ≤ a.U ij.1))
    (originalOmegaCocycle C E a)
    (originalOmegaCocycle C E (lFrames C a b))
    (originalLeftDivisorOmegaCocycle_refines C E a b)

/-- Exactly the same identification with H7's actual
right outer original Cartier B-linear section restriction. -/
theorem originalOmegaRightCartierRefinementSheaf_global :
    (originalOmegaRightCartierRefinementSheaf C E a b).app ⊤ =
      (originalOmegaRightChartRestriction C E a b).toLinearMap := by
  exact chartRefinementSheafHom_global
    (originalDivisorOpens C E b)
    (originalDivisorOpens C E (rFrames C a b))
    Prod.snd (fun ij => E.ι.preimage_mono
      (inf_le_right : twoAtlasOpens C a b ij ≤ b.U ij.2))
    (originalOmegaCocycle C E b)
    (originalOmegaCocycle C E (rFrames C a b))
    (originalRightDivisorOmegaCocycle_refines C E a b)

end ArithCoh.Mumford.OriginalS6Divisor
