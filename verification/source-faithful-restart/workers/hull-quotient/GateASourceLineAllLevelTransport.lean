import GateASourceLineActualTensorIso
import GateASourceLineLevelCoherence

/-! SOURCE ONLY. Concrete transports for the next all-level line equation.
The direct/staged equality is not asserted here: it still needs the canonical
pullback-frame theorem, not a supplied compatibility or marking premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineAllLevelTransport
open GateASourceLineTwistPullback GateASourceLineNodePullback
  GateASourceLineNodeRefinement GateASourceLineLevelCoherence GateASourceConstTower.Actual

private def comapHom {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X)
    {U : ℤ → Opens X} : ModCocycle U →* ModCocycle (fun i ↦ sourcePreimage f (U i)) where
  toFun := cocycleComap f
  map_one' := by apply ModCocycle.ext; intro i j; simp [cocycleComap, sourceSection] <;> rfl
  map_mul' a b := by apply ModCocycle.ext; intro i j; simp [cocycleComap, sourceSection] <;> rfl

private def refineHom {Y : LocallyRingedSpace.{u}} {U V : ℤ → Opens Y}
    (h : ∀ i, V i ≤ U i) : ModCocycle U →* ModCocycle V where
  toFun := Iut.SourceFaithful.RefinementGluingKernel.refineCocycle h
  map_one' := by
    apply ModCocycle.ext; intro i j
    simp only [Iut.SourceFaithful.RefinementGluingKernel.refineCocycle,
      ModCocycle.one_g, yres_one]
  map_mul' a b := by
    apply ModCocycle.ext; intro i j
    simp only [Iut.SourceFaithful.RefinementGluingKernel.refineCocycle,
      ModCocycle.mul_g, yres_mul]

variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

abbrev sourceCocycle (n : ℕ+) :=
  GateASourceEtaLevelLine.divisorCocycle ((actualTower D w htwo hw).R n)
    ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
    ((actualTower D w htwo hw).q_mem n)
abbrev sourceLine (n : ℕ+) :=
  GateASourceEtaLevelLine.quadraticLine ((actualTower D w htwo hw).R n)
    ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
    ((actualTower D w htwo hw).q_mem n)
abbrev sourcePowerLine (n : ℕ+) (r : ℕ) :=
  modTwist (SheafOfModules.unit (sourceChain D w htwo hw n).ringSheaf)
    (sourceCocycle D w htwo hw n ^ r)

/-- Power compatibility is derived from the CHECKED original compatibility
and the monoid maps of cocycle pullback/restriction, retaining k*r. -/
theorem actualPowerCompatibility (n m : ℕ+) (h : (n : ℕ) ∣ m) (r : ℕ) :
    Iut.SourceFaithful.RefinementGluingKernel.refineCocycle
      (fun i ↦ node_refines_preimage D w htwo hw n m h i)
      (cocycleComap (sourceLevel D w htwo hw n m h) (sourceCocycle D w htwo hw n ^ r)) =
      sourceCocycle D w htwo hw m ^ (((m : ℕ)/(n : ℕ))*r) := by
  let F := (refineHom (fun i ↦ node_refines_preimage D w htwo hw n m h i)).comp
    (comapHom (sourceLevel D w htwo hw n m h))
  have hb : F (sourceCocycle D w htwo hw n) =
      sourceCocycle D w htwo hw m ^ ((m : ℕ)/(n : ℕ)) :=
    GateASourceLineActualCocycleCompatibility.actualCocycleCompatibility D w htwo hw n m h
  change F (sourceCocycle D w htwo hw n ^ r) = _
  rw [map_pow, hb, ← pow_mul]

/-- Actual comparison for a power of the SAME constructed quadratic line.
No all-level equality or prescribed source marking is assumed. -/
def actualPowerPullbackIso (n m : ℕ+) (h : (n : ℕ) ∣ m) (r : ℕ) :
    (sourceLevel D w htwo hw n m h).pullbackModules.obj (sourcePowerLine D w htwo hw n r) ≅
      sourcePowerLine D w htwo hw m (((m : ℕ)/(n : ℕ))*r) :=
  ((pullbackModulesTwistIso (sourceLevel D w htwo hw n m h)
      (sourceCocycle D w htwo hw n ^ r)
      (GateASourceEtaLevelLine.nodeOpen_cover ((actualTower D w htwo hw).R n)
        ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
        ((actualTower D w htwo hw).q_mem n))).app
      (SheafOfModules.unit (sourceChain D w htwo hw n).ringSheaf)) ≪≫
    (modTwistFunctor (cocycleComap (sourceLevel D w htwo hw n m h)
      (sourceCocycle D w htwo hw n ^ r))).mapIso
      (sourceLevel D w htwo hw n m h).pullbackModulesUnitIso ≪≫
    Iut.SourceFaithful.RefinementGluingKernel.refinementIso
      (fun i ↦ node_refines_preimage D w htwo hw n m h i)
      (cocycleComap (sourceLevel D w htwo hw n m h) (sourceCocycle D w htwo hw n ^ r))
      (GateASourceEtaLevelLine.nodeOpen_cover ((actualTower D w htwo hw).R m)
        ((actualTower D w htwo hw).I m) ((actualTower D w htwo hw).q m)
        ((actualTower D w htwo hw).q_mem m)) ≪≫
    (modTwistFunctorCongr (actualPowerCompatibility D w htwo hw n m h r)).app
      (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)

/-- Canonical transport from direct pullback to the literal iterated pullback,
using the VERIFIED original sourceLevel_comp, not a generic map assumption. -/
def originalPullbackCompIso (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) :=
  (Hom.pullbackModulesCongr (sourceLevel_comp D w htwo hw n m p h₁ h₂).symm).app
    (sourceLine D w htwo hw n) ≪≫
    ((Hom.pullbackModulesComp (sourceLevel D w htwo hw m p h₂)
      (sourceLevel D w htwo hw n m h₁)).app (sourceLine D w htwo hw n)).symm

/-- Fully constructed staged comparison to be compared with the accepted
actualTensorPullbackIso(n,p). The equality is a subsequent proof goal. -/
def stagedTensorComparison (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) :
    (sourceLevel D w htwo hw n p (h₁.trans h₂)).pullbackModules.obj
      (sourceLine D w htwo hw n) ≅
      sourcePowerLine D w htwo hw p ((p : ℕ)/(n : ℕ)) :=
  originalPullbackCompIso D w htwo hw n m p h₁ h₂ ≪≫
    (sourceLevel D w htwo hw m p h₂).pullbackModules.mapIso
      (GateASourceLineActualTensorIso.actualTensorPullbackIso D w htwo hw n m h₁) ≪≫
    actualPowerPullbackIso D w htwo hw m p h₂ ((m : ℕ)/(n : ℕ)) ≪≫
    (modTwistFunctorCongr (congrArg (fun k : ℕ ↦ sourceCocycle D w htwo hw p ^ k)
      (GateALevelRootCover.ConstTower.div_mul_div h₁ h₂))).app
        (SheafOfModules.unit (sourceChain D w htwo hw p).ringSheaf)
end Iut.SourceFaithful.GateASourceLineAllLevelTransport
#print axioms Iut.SourceFaithful.GateASourceLineAllLevelTransport.actualPowerCompatibility
#print axioms Iut.SourceFaithful.GateASourceLineAllLevelTransport.actualPowerPullbackIso
#print axioms Iut.SourceFaithful.GateASourceLineAllLevelTransport.stagedTensorComparison
