import RequestProject.RelativeCanonical.GeometricComplexRankPointFibre
import RequestProject.RelativeCanonical.RankFrameRestrictionIso
import RequestProject.Archimedean.OrderedFamily.ComplexOrderedQuotient

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Original ordered quotient point-fibre coordinates

SOURCE ONLY; not compiled or accepted. The RankFrameRestrictionIso import
is a separately pinned prerequisite: producer compilation was reported
successful; its complete type/axiom audit remains pending.
This adapter applies its actual rank-r sheaf frame to the existing actual
geometric fibre of orderedQuotient. The input frame is the original natural
ModuleRankFrameOn, not an independently chosen vector-space equivalence.

The two geometric inputs remain explicit: a chart containing the point
in the form of a scheme-map factorization, and a rank frame on that chart.
The accepted orderedQuotient_locallyRank supplies the latter locally at
every parameter, including collisions and r=0. Choosing/factoring a chart
is not silently assumed to have occurred here.

The result is not a comparison with H0 of a specialized quotient on the
curve and is not yet the determinant-of-cohomology fibre comparison.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
  (E : (complexFibre C σ).Modules)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)

/-- Literal original quotient fibre, still Gamma of the actual point pullback. -/
abbrev orderedQuotientGeometricPointFibre : ModuleCat ℂ :=
  GeometricComplexPointFibre (orderedQuotient C σ r E) b

/-- The same natural rank-r quotient frame induces actual point coordinates.
No cohomology, pushforward base change, or kernel exactness premise occurs. -/
def orderedQuotientPointCoordinates
    (U : (orderedParameters C σ r).left.Opens)
    (bU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hbU : bU ≫ U.ι = b)
    (A : ModuleRankFrameOn (orderedQuotient C σ r E) U r) :
    orderedQuotientGeometricPointFibre C σ r E b ≃ₗ[ℂ] (Fin r → ℂ) :=
  geometricComplexRankPointFibreCoordinates (orderedQuotient C σ r E) b
    U bU hbU (rankFrameRestrictionIso A)

/-- The induced map is an isomorphism of the original pulled sheaf itself. -/
def orderedQuotientPointPullbackFreeIso
    (U : (orderedParameters C σ r).left.Opens)
    (bU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hbU : bU ≫ U.ι = b)
    (A : ModuleRankFrameOn (orderedQuotient C σ r E) U r) :
    (Scheme.Modules.pullback b).obj (orderedQuotient C σ r E) ≅
      SheafOfModules.free (R := (Spec (CommRingCat.of ℂ)).ringCatSheaf) (Fin r) :=
  pointPullbackRankFrameIso (orderedQuotient C σ r E) b
    U bU hbU (rankFrameRestrictionIso A)

/-- Changing quotient rank frames pulls back their actual sheaf change. -/
theorem orderedQuotientPointPullbackFreeIso_change
    (U : (orderedParameters C σ r).left.Opens)
    (bU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hbU : bU ≫ U.ι = b)
    (A₁ A₂ : ModuleRankFrameOn (orderedQuotient C σ r E) U r) :
    (orderedQuotientPointPullbackFreeIso C σ r E b U bU hbU A₂).inv ≫
        (orderedQuotientPointPullbackFreeIso C σ r E b U bU hbU A₁).hom =
      (SheafOfModules.pullbackObjFreeIso bU.toRingCatSheafHom (Fin r)).inv ≫
        (Scheme.Modules.pullback bU).map
          ((rankFrameRestrictionIso A₂).inv ≫ (rankFrameRestrictionIso A₁).hom) ≫
        (SheafOfModules.pullbackObjFreeIso bU.toRingCatSheafHom (Fin r)).hom :=
  pointPullbackRankFrameIso_change (orderedQuotient C σ r E) b U bU hbU
    (rankFrameRestrictionIso A₁) (rankFrameRestrictionIso A₂)

end ArithCoh.Archimedean.ThetaFamily
