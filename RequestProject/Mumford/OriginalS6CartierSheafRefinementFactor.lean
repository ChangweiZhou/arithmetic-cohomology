module

public import RequestProject.Mumford.OriginalS6LineFrameRefinementSheafIdentity
public import RequestProject.Mumford.OriginalS6CurveOmegaRefinementGauge
public import RequestProject.Mumford.OriginalS6CanonicalDivisorNormInput
public import RequestProject.Mumford.OriginalS6DivisorAtlasChanges

/-!
# G1.9 — original Cartier sheaf atlas change factors through TRUE curve refinement

The canonical original Cartier sheaf presentation used by S6 is

  phi_a : E^*omega --> Chart(E^-1(a.U), E^*g_a)
        = E^*(lineFrameIso(a)^-1); pullbackChartIso(a).

Previously `OriginalS6CurveOmegaRefinementGauge` proved the
a→b original-curve omega section groupoid factors through the
ACTUAL two-cover refinements a→left, the inverse original frame
gauge left→right, and right→b.

The new `OriginalS6LineFrameRefinementSheafIdentity`
upgrades those geometric refinement maps to real MODULE SHEAF
morphisms, equal to the change of native lineFrameIso
presentations on EVERY open of the original curve.

This file makes the desired original E comparison precise:
the ACTUAL S6 Cartier atlas-change sheaf isomorphism
`originalOmegaAtlasSheafChange C E a b` is exactly the
conjugate of the pulled-back original-curve change

   Chart_E(a)
      --pullbackChartIso(a)^-1--> E^*Chart_C(a)
      --E^*(lineFrameIso(a) ; lineFrameIso(b)^-1)-->
         E^*Chart_C(b)
      --pullbackChartIso(b)--> Chart_E(b).

This is a genuine equality of original sheaf isomorphisms
using the existing native definitions and functoriality, not
a Picard identity or a provided comparison scalar. It fixes
the geometric diagram through which BOTH true original
chart-refinement outer multiplication squares must pass.

The still-missing last geometric step is the NATURALITY of the
native `pullbackChartIso` along the actual chart-refinement
sheaf morphism, i.e. whether this conjugated sheaf map is
literally the componentwise Cartier chart-refinement map
constructed in H7. That square will have to be proved on the
actual pulled-back chart frames. The present identity does
not assert it.

No Lean/Lake/CI or axiom audit. Uncompiled source candidates.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom
open ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

/-- The TRUE original omega sheaf change on C.X, not merely
on the source/target Picard classes. Its components are
explicitly the two native original lineFrameIso presentations. -/
noncomputable def originalCurveOmegaChangeIso :
    chartModule a.U (lineFrameCocycle a.U a.A) ≅
      chartModule b.U (lineFrameCocycle b.U b.A) :=
  (lineFrameIso a.U a.A a.cover) ≪≫
    (lineFrameIso b.U b.A b.cover).symm

/-- Original S6 Cartier chart change, with every native
pullback/frame factor retained, is literally the sheaf-pullback
of the original geometric omega change conjugated by the
two true pullbackChartIso presentations. -/
theorem originalOmegaAtlasSheafChange_eq_pulledbackCurve :
    originalOmegaAtlasSheafChange C E a b =
      (pullbackChartIso E.ι (lineFrameCocycle a.U a.A) a.cover).symm ≪≫
        (Scheme.Modules.pullback E.ι).mapIso
          (originalCurveOmegaChangeIso C a b) ≪≫
        (pullbackChartIso E.ι (lineFrameCocycle b.U b.A) b.cover) := by
  unfold originalOmegaAtlasSheafChange originalCurveOmegaChangeIso
    originalOmegaRestrictedChartIso
  simp [Category.assoc]

/-- The true original curve omega sheaf chart comparison
agrees at the SHEAF level with the two outer actual
refinement morphisms and the middle inverse original
frame-gauge iso. Nothing is asserted merely on H0. -/
theorem originalCurveOmegaChangeIso_refinement_factor :
    (originalCurveOmegaChangeIso C a b).hom =
      ((chartRefinementSheafHom
          a.U (twoAtlasOpens C a b)
          Prod.fst (fun ij => inf_le_left)
          (lineFrameCocycle a.U a.A)
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b))
          (lineFrameCocycle_refines_original
            a.U (twoAtlasOpens C a b)
            Prod.fst (fun ij => inf_le_left) a.A)) ≫
        ((lineFrameIso (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b) (twoAtlas_cover C a b)) ≪≫
         (lineFrameIso (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b) (twoAtlas_cover C a b)).symm).hom) ≫
      ((lineFrameIso (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b) (twoAtlas_cover C a b)).hom ≫
        (lineFrameIso b.U b.A b.cover).inv) := by
  rw [chartRefinementSheafHom_lineFrameIso
    a.U (twoAtlasOpens C a b)
    Prod.fst (fun ij => inf_le_left) a.A
    a.cover (twoAtlas_cover C a b)]
  unfold originalCurveOmegaChangeIso
  simp [Category.assoc]

/-- Applying the ORIGINAL Cartier immersion's pullback
functor preserves the genuine a→left→right→b SHEAF diagram.
Unlike a global-section comparison, this is an equality
inside the actual category of module sheaves on the Cartier
divisor E. The only missing step to the H7 componentwise map
is the `pullbackChartIso` naturality square. -/
theorem originalCartierOmegaCurveRefinement_pullback :
    (Scheme.Modules.pullback E.ι).map
      (originalCurveOmegaChangeIso C a b).hom =
    (Scheme.Modules.pullback E.ι).map
      (((chartRefinementSheafHom
          a.U (twoAtlasOpens C a b)
          Prod.fst (fun ij => inf_le_left)
          (lineFrameCocycle a.U a.A)
          (lineFrameCocycle (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b))
          (lineFrameCocycle_refines_original
            a.U (twoAtlasOpens C a b)
            Prod.fst (fun ij => inf_le_left) a.A)) ≫
        ((lineFrameIso (twoAtlasOpens C a b)
            (twoAtlasLeftFrames C a b) (twoAtlas_cover C a b)) ≪≫
         (lineFrameIso (twoAtlasOpens C a b)
            (twoAtlasRightFrames C a b) (twoAtlas_cover C a b)).symm).hom) ≫
        ((lineFrameIso (twoAtlasOpens C a b)
          (twoAtlasRightFrames C a b) (twoAtlas_cover C a b)).hom ≫
          (lineFrameIso b.U b.A b.cover).inv)) := by
  exact congrArg (Scheme.Modules.pullback E.ι).map
    (originalCurveOmegaChangeIso_refinement_factor C a b)

end ArithCoh.Mumford.OriginalS6Divisor
