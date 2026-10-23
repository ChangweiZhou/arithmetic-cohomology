import LocalTemperedNativeCoverMarkedPoint
import LocalTemperedNativeCoverRationalRestriction
import LocalTemperedNativeCoverDoubleAction
import LocalSourceBindingNativeScheme

/-!
# The actual covering-point action restricts to the original residue action

The base ring here is the ORIGINAL nativeAffine.R, not a substituted native
coordinate ring. Its map to the actual doubled normalization is the
existing nativeCoordinateEquiv followed by the literal cover inclusion.
The previously proved whole-residue marking constructs the scalar tower.

Draft pending scoped verification; no arithmetic normalization is asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
open NumberField CategoryTheory Pi1.Orbifold TemperedFundamentalGroups
open Iut.Anabelian Iut.Anabelian.Genuine

namespace Iut.SourceFaithful.LocalTemperedNativeCoverMarkedAction

open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueConstruction
open LocalSourceBindingNativeDoubleCover LocalSourceBindingNativeScheme
open LocalTemperedNativeCoverDoublePoint LocalTemperedNativeCoverMarkedPoint

private theorem map_smul_trivial_source {R S A B : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Group A] [Group B] [MulSemiringAction A R]
    [MulSemiringAction B S] [Subsingleton B] (b : B) (r : R) :
    algebraMap R S ((1 : B →* A) b • r) = b • algebraMap R S r := by
  have hb : b = 1 := Subsingleton.elim _ _
  simp [hb]

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w))

abbrev UpperR := (galoisData (localCurve h27 D w).E
  (doubledCurve h27 D htwo w hw z).level (doubledCurve h27 D htwo w hw z).M false).R
abbrev UpperA := (galoisData (localCurve h27 D w).E
  (doubledCurve h27 D htwo w hw z).level (doubledCurve h27 D htwo w hw z).M false).A

def coverAlgebra : Algebra (nativeAffine h27 D w).R (UpperR h27 D htwo w hw z) :=
  ((sourceNativeInclusion h27 D htwo w hw z).toRingHom.comp
    (nativeCoordinateEquiv h27 D w).toRingHom).toAlgebra

local instance coverTower :
    letI := coverAlgebra h27 D htwo w hw z
    IsScalarTower (K h27 D w) (nativeAffine h27 D w).R (UpperR h27 D htwo w hw z) := by
  letI := coverAlgebra h27 D htwo w hw z
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  exact ((sourceNativeInclusion h27 D htwo w hw z).commutes a).symm.trans
    (congrArg (sourceNativeInclusion h27 D htwo w hw z)
      ((nativeCoordinateEquiv h27 D w).commutes a).symm)

def coverOrbMap :
    letI := coverAlgebra h27 D htwo w hw z
    OrbMap (nativeAffine h27 D w).R (nativeAffine h27 D w).A
      (UpperR h27 D htwo w hw z) (UpperA h27 D htwo w hw z) := by
  letI := coverAlgebra h27 D htwo w hw z
  letI := LocalTemperedNativeCoverGenuine.native_scheme_subsingleton
    (localCurve h27 D w).E (doubledCurve h27 D htwo w hw z).level
    (doubledCurve h27 D htwo w hw z).M
  refine { α := 1, map_smul := ?_, injective := ?_ }
  · intro a r
    exact map_smul_trivial_source a r
  · intro a b hab
    apply (nativeCoordinateEquiv h27 D w).injective
    apply AffOrbicurve.ringMap_injective (xG (localCurve h27 D w).E)
      (geom_le_geom (localCurve h27 D w).E (by decide : 0 < 2) rfl
        (coverMembership h27 D htwo w hw z))
    exact hab

variable (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ)

local instance completionClosureAlgebra :
    Algebra (K h27 D w) (LocalTemperedNativePoint.Closure h27 D w) :=
  (ActualLocalFieldRealization.completionEmbedding
    (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toAlgebra

/-- The original residue marking DERIVES the compatibility of scalar maps
at the actual covering point. -/
theorem coveringPointTower :
    letI := coverAlgebra h27 D htwo w hw z
    letI := (doubledEvaluation h27 D htwo w hw z tau htau j).toRingHom.toAlgebra
    letI := LocalTemperedNativePoint.pointBaseAlgebra h27 D w
      (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
    IsScalarTower (nativeAffine h27 D w).R (UpperR h27 D htwo w hw z) (K h27 D w) := by
  letI := coverAlgebra h27 D htwo w hw z
  letI := (doubledEvaluation h27 D htwo w hw z tau htau j).toRingHom.toAlgebra
  letI := LocalTemperedNativePoint.pointBaseAlgebra h27 D w
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
  exact IsScalarTower.of_algebraMap_eq fun a =>
    (doubledEvaluation_restricts_original h27 D htwo w hw z tau htau j a).symm

/-- On the ORIGINAL target fibre, the full actual covering-point action
restricts to the already established originalPointAction. All point-dependent
algebra dictionaries are supplied explicitly, retaining the original maps. -/
theorem coveringPointAction_restrict (sigma : GK h27 D w) :
  letI := coverAlgebra h27 D htwo w hw z
  letI := coverTower h27 D htwo w hw z
  letI := LocalTemperedNativePoint.pointBaseAlgebra h27 D w
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
  letI := (doubledEvaluation h27 D htwo w hw z tau htau j).toRingHom.toAlgebra
  letI := LocalTemperedNativePoint.pointClosureAlgebra h27 D w
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
  letI := LocalTemperedNativeCoverAction.pointClosureAlgebra (Ωp := LocalTemperedNativePoint.Closure h27 D w)
    (localCurve h27 D w).E
    (doubledCurve h27 D htwo w hw z).level (doubledCurve h27 D htwo w hw z).M
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)
  letI := LocalTemperedNativePoint.basePointClosureTower h27 D w
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
  letI := LocalTemperedNativePoint.pointBaseClosureTower h27 D w
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
  letI := LocalTemperedNativeCoverAction.pointBaseTower (Ωp := LocalTemperedNativePoint.Closure h27 D w)
    (localCurve h27 D w).E
    (doubledCurve h27 D htwo w hw z).level (doubledCurve h27 D htwo w hw z).M
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)
  letI := LocalTemperedNativeCoverAction.pointClosureTower (Ωp := LocalTemperedNativePoint.Closure h27 D w)
    (localCurve h27 D w).E
    (doubledCurve h27 D htwo w hw z).level (doubledCurve h27 D htwo w hw z).M
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)
  letI := coveringPointTower h27 D htwo w hw z tau htau j
  letI : IsScalarTower (nativeAffine h27 D w).R (UpperR h27 D htwo w hw z)
      (LocalTemperedNativePoint.Closure h27 D w) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change ActualLocalFieldRealization.completionEmbedding
          (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)
          ((nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).val a) =
        ActualLocalFieldRealization.completionEmbedding
          (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)
          (doubledEvaluation h27 D htwo w hw z tau htau j
            (sourceNativeInclusion h27 D htwo w hw z (nativeCoordinateEquiv h27 D w a)))
      exact congrArg (ActualLocalFieldRealization.completionEmbedding
        (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w))
        (doubledEvaluation_restricts_original h27 D htwo w hw z tau htau j a).symm
  letI : Algebra.IsAlgebraic (K h27 D w) (LocalTemperedNativePoint.Closure h27 D w) :=
    ActualOriginalThetaNativeConstants.constants_isAlgebraic h27 D w
  temperedPi1Map (coverOrbMap h27 D htwo w hw z)
    (LocalTemperedNativePoint.pointValuation h27 D w)
    (LocalTemperedNativePoint.pointValuation_comap h27 D w)
    (LocalTemperedNativeCoverAction.pointAction (localCurve h27 D w).E
      (doubledCurve h27 D htwo w hw z).level (doubledCurve h27 D htwo w hw z).M
      (branchPoint h27 D htwo w hw z tau j)
      (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)
      (LocalTemperedNativePoint.BaseValuation h27 D w)
      (LocalTemperedNativePoint.pointValuation h27 D w)
      (LocalTemperedNativePoint.pointValuation_comap h27 D w)
      (LocalTemperedNativePoint.nativeAut h27 D w sigma)) =
    LocalTemperedNativePoint.originalPointAction h27 D w htwo hw z j sigma := by
  letI := coverAlgebra h27 D htwo w hw z
  letI := coverTower h27 D htwo w hw z
  letI := LocalTemperedNativePoint.pointBaseAlgebra h27 D w
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
  letI := (doubledEvaluation h27 D htwo w hw z tau htau j).toRingHom.toAlgebra
  letI := LocalTemperedNativePoint.pointClosureAlgebra h27 D w
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
  letI := LocalTemperedNativeCoverAction.pointClosureAlgebra (Ωp := LocalTemperedNativePoint.Closure h27 D w)
    (localCurve h27 D w).E
    (doubledCurve h27 D htwo w hw z).level (doubledCurve h27 D htwo w hw z).M
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)
  letI := LocalTemperedNativePoint.basePointClosureTower h27 D w
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
  letI := LocalTemperedNativePoint.pointBaseClosureTower h27 D w
    (nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j))
  letI := LocalTemperedNativeCoverAction.pointBaseTower (Ωp := LocalTemperedNativePoint.Closure h27 D w)
    (localCurve h27 D w).E
    (doubledCurve h27 D htwo w hw z).level (doubledCurve h27 D htwo w hw z).M
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)
  letI := LocalTemperedNativeCoverAction.pointClosureTower (Ωp := LocalTemperedNativePoint.Closure h27 D w)
    (localCurve h27 D w).E
    (doubledCurve h27 D htwo w hw z).level (doubledCurve h27 D htwo w hw z).M
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)
  letI := coveringPointTower h27 D htwo w hw z tau htau j
  letI : IsScalarTower (nativeAffine h27 D w).R (UpperR h27 D htwo w hw z)
      (LocalTemperedNativePoint.Closure h27 D w) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change ActualLocalFieldRealization.completionEmbedding
          (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)
          ((nativeEvaluation h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)).val a) =
        ActualLocalFieldRealization.completionEmbedding
          (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)
          (doubledEvaluation h27 D htwo w hw z tau htau j
            (sourceNativeInclusion h27 D htwo w hw z (nativeCoordinateEquiv h27 D w a)))
      exact congrArg (ActualLocalFieldRealization.completionEmbedding
        (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w))
        (doubledEvaluation_restricts_original h27 D htwo w hw z tau htau j a).symm
  letI : Algebra.IsAlgebraic (K h27 D w) (LocalTemperedNativePoint.Closure h27 D w) :=
    ActualOriginalThetaNativeConstants.constants_isAlgebraic h27 D w
  exact LocalTemperedNativeCoverRationalRestriction.rationalAction_restrict
    (LocalTemperedNativePoint.BaseValuation h27 D w) (coverOrbMap h27 D htwo w hw z)
    (LocalTemperedNativePoint.pointValuation h27 D w)
    (LocalTemperedNativePoint.pointValuation_comap h27 D w)
    (LocalTemperedNativePoint.nativeAut h27 D w sigma)

end Iut.SourceFaithful.LocalTemperedNativeCoverMarkedAction

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverMarkedAction.coverOrbMap
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverMarkedAction.coveringPointTower
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverMarkedAction.coveringPointAction_restrict
