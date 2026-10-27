import GateASourceLineAllLevelCoefficientCoherence
import Iut.SourceFaithful.Algebra.PullbackCompositeMates
/-! SOURCE ONLY. The direct and staged ACTUAL power-line comparisons, with
all original quotient factors and canonical pullback-composition transport.
No source Pic/absolute marking/two-lift or eta conclusion is inferred. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineAllLevelCoherence
open GateASourceLineAllLevelTransport GateASourceLineAllLevelAdjoints
  GateASourceLineAllLevelCoefficientCoherence GateASourceLineNodePullback
  GateASourceLineLevelCoherence GateASourceConstTower.Actual
open Iut.SourceFaithful.TwistCoefficientComposition
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

def powerPullbackCompIso (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) (r : ℕ) :=
  (Hom.pullbackModulesCongr (sourceLevel_comp D w htwo hw n m p h₁ h₂).symm).app
    (sourcePowerLine D w htwo hw n r) ≪≫
      ((Hom.pullbackModulesComp (sourceLevel D w htwo hw m p h₂)
        (sourceLevel D w htwo hw n m h₁)).app (sourcePowerLine D w htwo hw n r)).symm

def stagedPowerIso (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) (r : ℕ) :=
  powerPullbackCompIso D w htwo hw n m p h₁ h₂ r ≪≫
    (sourceLevel D w htwo hw m p h₂).pullbackModules.mapIso
      (actualPowerPullbackIso D w htwo hw n m h₁ r) ≪≫
    actualPowerPullbackIso D w htwo hw m p h₂ (((m : ℕ)/(n : ℕ))*r) ≪≫
    targetPowerIso D w htwo hw n m p h₁ h₂ r

/-- Actual all-level direct-versus-staged equality. Every coefficient identity
used here is derived from the checked frame map and original sourceLevel_comp. -/
theorem actualPowerPullbackIso_comp (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m)
    (h₂ : (m : ℕ) ∣ p) (r : ℕ) :
    actualPowerPullbackIso D w htwo hw n p (h₁.trans h₂) r =
      stagedPowerIso D w htwo hw n m p h₁ h₂ r := by
  apply Iso.ext
  apply ((sourceLevel D w htwo hw n p (h₁.trans h₂)).pullbackModulesAdj.homEquiv
    (sourcePowerLine D w htwo hw n r)
    (sourcePowerLine D w htwo hw p (((p : ℕ)/(n : ℕ))*r))).injective
  have hd := actualPowerPullbackIso_adjoint D w htwo hw n p (h₁.trans h₂) r
  have hs := PullbackCompositeMates.actual_comp_adjoint
    (sourceLevel D w htwo hw n m h₁) (sourceLevel D w htwo hw m p h₂)
    (sourceLevel D w htwo hw n p (h₁.trans h₂))
    (sourceLevel_comp D w htwo hw n m p h₁ h₂)
    (sourcePowerLine D w htwo hw n r)
    (sourcePowerLine D w htwo hw m (((m : ℕ)/(n : ℕ))*r))
    (sourcePowerLine D w htwo hw p (((p : ℕ)/(m : ℕ))*(((m : ℕ)/(n : ℕ))*r)))
    (actualPowerPullbackIso D w htwo hw n m h₁ r).hom
    (actualPowerPullbackIso D w htwo hw m p h₂ (((m : ℕ)/(n : ℕ))*r)).hom
  simp only [actualPowerPullbackIso_adjoint] at hs
  have hc := actualCoefficientCoherence D w htwo hw n m p h₁ h₂ r
  have hpre := hs.trans hc
  have hpost := congrArg (fun z ↦ z ≫
    (SheafOfModules.pushforward (sourceLevel D w htwo hw n p (h₁.trans h₂)).toRingSheafHom).map
      (targetPowerIso D w htwo hw n m p h₁ h₂ r).hom) hpre
  have hn := (sourceLevel D w htwo hw n p (h₁.trans h₂)).pullbackModulesAdj.homEquiv_naturality_right
    ((powerPullbackCompIso D w htwo hw n m p h₁ h₂ r).hom ≫
      (sourceLevel D w htwo hw m p h₂).pullbackModules.map
        (actualPowerPullbackIso D w htwo hw n m h₁ r).hom ≫
      (actualPowerPullbackIso D w htwo hw m p h₂ (((m : ℕ)/(n : ℕ))*r)).hom)
    (targetPowerIso D w htwo hw n m p h₁ h₂ r).hom
  have hcancel : directAdjustedAdjoint D w htwo hw n m p h₁ h₂ r ≫
      (SheafOfModules.pushforward (sourceLevel D w htwo hw n p (h₁.trans h₂)).toRingSheafHom).map
        (targetPowerIso D w htwo hw n m p h₁ h₂ r).hom =
      powerAdjoint D w htwo hw n p (h₁.trans h₂) r := by
    simp only [directAdjustedAdjoint, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, Functor.map_id, Category.comp_id]
  have hstaged := hn.trans (hpost.trans hcancel)
  exact hd.trans (by
    simpa only [stagedPowerIso, powerPullbackCompIso, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc] using hstaged.symm)
end Iut.SourceFaithful.GateASourceLineAllLevelCoherence
#print axioms Iut.SourceFaithful.GateASourceLineAllLevelCoherence.actualPowerPullbackIso_comp
