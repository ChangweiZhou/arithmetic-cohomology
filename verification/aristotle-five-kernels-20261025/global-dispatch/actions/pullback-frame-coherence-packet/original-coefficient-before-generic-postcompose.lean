import GateASourceLineAllLevelAdjoints
import GateASourceLineLevelCoherence
import Iut.SourceFaithful.Algebra.TwistCoefficientComposition
/-! SOURCE ONLY. Actual all-level coefficient coherence, from derived frame
formulas and the checked equality of original base-chain maps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineAllLevelCoefficientCoherence
open GateASourceLineAllLevelTransport GateASourceLineAllLevelAdjoints
  GateASourceLineNodePullback GateASourceLineNodeRefinement GateASourceLineLevelCoherence
  GateASourceConstTower.Actual GateASourceLineTwistPullback
open Iut.SourceFaithful.TwistCoefficientComposition
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

theorem targetExponent_eq (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) (r : ℕ) :
    ((p : ℕ)/(m : ℕ))*(((m : ℕ)/(n : ℕ))*r) = ((p : ℕ)/(n : ℕ))*r := by
  rw [← Nat.mul_assoc, GateALevelRootCover.ConstTower.div_mul_div h₁ h₂]

def targetPowerIso (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) (r : ℕ) :
    sourcePowerLine D w htwo hw p (((p : ℕ)/(m : ℕ))*(((m : ℕ)/(n : ℕ))*r)) ≅
      sourcePowerLine D w htwo hw p (((p : ℕ)/(n : ℕ))*r) :=
  (modTwistFunctorCongr (congrArg (fun k : ℕ ↦ sourceCocycle D w htwo hw p ^ k)
    (targetExponent_eq n m p h₁ h₂ r))).app
      (SheafOfModules.unit (sourceChain D w htwo hw p).ringSheaf)

def directAdjustedAdjoint (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) (r : ℕ) :=
  powerAdjoint D w htwo hw n p (h₁.trans h₂) r ≫
    (SheafOfModules.pushforward (sourceLevel D w htwo hw n p (h₁.trans h₂)).toRingSheafHom).map
      (targetPowerIso D w htwo hw n m p h₁ h₂ r).inv

private theorem congrInv_frame {Y : LocallyRingedSpace.{u}} {V : ℤ → Opens Y}
    {a b : ModCocycle V} (hab : a = b) {W : Opens Y}
    (s : (modTwist (SheafOfModules.unit Y.ringSheaf) b).val.obj (op W)) (i : ℤ) :
    modTwistComp (((modTwistFunctorCongr hab).app
      (SheafOfModules.unit Y.ringSheaf)).inv.val.app (op W) s) i = modTwistComp s i := rfl

private theorem directAdjusted_frame (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m)
    (h₂ : (m : ℕ) ∣ p) (r : ℕ) (A : Opens (sourceChain D w htwo hw n))
    (s : (sourcePowerLine D w htwo hw n r).val.obj (op A)) (i : ℤ) :
    modTwistComp ((directAdjustedAdjoint D w htwo hw n m p h₁ h₂ r).val.app (op A) s) i =
      pulledCoeff (sourceLevel D w htwo hw n p (h₁.trans h₂))
        (fun i ↦ node_refines_preimage D w htwo hw n p (h₁.trans h₂) i) s i := by
  let f := sourceLevel D w htwo hw n p (h₁.trans h₂)
  let t := (powerAdjoint D w htwo hw n p (h₁.trans h₂) r).val.app (op A) s
  have hm := PresheafOfModules.pushforward_map_app_apply f.toRingSheafHom.hom
    (targetPowerIso D w htwo hw n m p h₁ h₂ r).inv.val (op A) t
  exact (congrArg (fun z ↦ modTwistComp z i) hm).trans
    ((congrInv_frame _ t i).trans (powerAdjoint_frame D w htwo hw n p (h₁.trans h₂) r A s i))

/-- The direct and staged ACTUAL coefficient maps coincide, including the
original base-map equality and all quotient factors. No coherence is assumed. -/
theorem actualCoefficientCoherence (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m)
    (h₂ : (m : ℕ) ∣ p) (r : ℕ) :
    powerAdjoint D w htwo hw n m h₁ r ≫
      (SheafOfModules.pushforward (sourceLevel D w htwo hw n m h₁).toRingSheafHom).map
        (powerAdjoint D w htwo hw m p h₂ (((m : ℕ)/(n : ℕ))*r)) ≫
      (SheafOfModules.pushforwardComp
        (sourceLevel D w htwo hw n m h₁).toRingSheafHom
        (sourceLevel D w htwo hw m p h₂).toRingSheafHom).hom.app
          (sourcePowerLine D w htwo hw p (((p : ℕ)/(m : ℕ))*(((m : ℕ)/(n : ℕ))*r))) ≫
      (pushforwardCongr (sourceLevel_comp D w htwo hw n m p h₁ h₂)).hom.app
        (sourcePowerLine D w htwo hw p (((p : ℕ)/(m : ℕ))*(((m : ℕ)/(n : ℕ))*r))) =
      directAdjustedAdjoint D w htwo hw n m p h₁ h₂ r :=
  coefficientHom_comp_of_eq
    (sourceLevel D w htwo hw n m h₁) (sourceLevel D w htwo hw m p h₂)
    (fun i ↦ node_refines_preimage D w htwo hw n m h₁ i)
    (fun i ↦ node_refines_preimage D w htwo hw m p h₂ i)
    (sourceLevel D w htwo hw n p (h₁.trans h₂))
    (sourceLevel_comp D w htwo hw n m p h₁ h₂)
    (fun i ↦ node_refines_preimage D w htwo hw n p (h₁.trans h₂) i)
    (sourceCocycle D w htwo hw n ^ r)
    (sourceCocycle D w htwo hw m ^ (((m : ℕ)/(n : ℕ))*r))
    (sourceCocycle D w htwo hw p ^ (((p : ℕ)/(m : ℕ))*(((m : ℕ)/(n : ℕ))*r)))
    (powerAdjoint D w htwo hw n m h₁ r)
    (powerAdjoint D w htwo hw m p h₂ (((m : ℕ)/(n : ℕ))*r))
    (directAdjustedAdjoint D w htwo hw n m p h₁ h₂ r)
    (powerAdjoint_frame D w htwo hw n m h₁ r)
    (powerAdjoint_frame D w htwo hw m p h₂ (((m : ℕ)/(n : ℕ))*r))
    (directAdjusted_frame D w htwo hw n m p h₁ h₂ r)
end Iut.SourceFaithful.GateASourceLineAllLevelCoefficientCoherence
#print axioms Iut.SourceFaithful.GateASourceLineAllLevelCoefficientCoherence.targetExponent_eq
#print axioms Iut.SourceFaithful.GateASourceLineAllLevelCoefficientCoherence.actualCoefficientCoherence
