module
public import RequestProject.RelativeCanonical.PullbackUnit
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Analysis.Complex.Basic

/-!
# The original geometric point fibre in scalar coordinates

This is a new source reconstruction after loss of the unpublished workspace.
It is not yet kernel-checked. It is a prerequisite of the Faltings Theorem 1(iii)
point-fibre norm: the carrier below is the global sections of the actual
pullback of the original module sheaf along the original complex point.
No line carrier or metric is replaced by a chosen copy of the scalars.
The generic constructor takes an actual local sheaf isomorphism; the Cartier
application must still produce that isomorphism from its original equation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)

/-- The fibre is the actual sheaf pullback followed by the original global
section functor, retaining its canonical complex scalar action. -/
abbrev GeometricComplexPointFibre : ModuleCat ℂ :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
    ((Scheme.Modules.pullback p).obj F)

/-- A genuine local scalar frame gives a frame of the genuine point pullback.
The factorization equality is an equality of the original scheme morphisms. -/
def pointPullbackFrameIso (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (Scheme.Modules.pullback p).obj F ≅
      SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf :=
  (Scheme.Modules.pullbackCongr hp.symm).app F ≪≫
    (Scheme.Modules.pullbackComp pU U.ι).symm.app F ≪≫
    (Scheme.Modules.pullback pU).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app F ≪≫
        e) ≪≫
    pullbackUnitIso pU

/-- Canonical coordinates of the structure-sheaf fibre use the tilde/Gamma
unit, rather than a separately chosen vector-space isomorphism. -/
def geometricComplexUnitFibreIso :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
      (SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf) ≅
        ModuleCat.of ℂ ℂ :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (tildeSelf (R := CommRingCat.of ℂ)).symm ≪≫
    ((tilde.toTildeΓNatIso (R := CommRingCat.of ℂ)).app (ModuleCat.of ℂ ℂ)).symm

/-- The scalar coordinate is constructed on the original geometric fibre
from the actual local sheaf frame and the actual point factorization. -/
def geometricComplexPointFibreCoordinates (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (pointPullbackFrameIso F p U pU hp e) ≪≫
    geometricComplexUnitFibreIso).toLinearEquiv

theorem geometricComplexPointFibreCoordinates_injective (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    Function.Injective (geometricComplexPointFibreCoordinates F p U pU hp e) :=
  (geometricComplexPointFibreCoordinates F p U pU hp e).injective

end ArithCoh.RelativeCanonical

