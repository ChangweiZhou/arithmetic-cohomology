import GateASourceLineNodePullback

/-! SOURCE-ONLY. Actual tensor target and local frames for the SAME coherent
quadratic line. This does not identify EtTh's prescribed L_n. The remaining
cross-level map must use sourceNodePullbackSquare and actual overlap pullback;
its existence is not supplied as a hypothesis here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
universe u
namespace Iut.SourceFaithful.GateASourceLineTensorFrame
open GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
private abbrev C (m : ℕ+) := GateASourceEtaLevelLine.divisorCocycle
  ((T D w htwo hw).R m) ((T D w htwo hw).I m)
  ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m)
private abbrev Y (m : ℕ+) := GateASourceLineNodePullback.sourceChain D w htwo hw m

/-- Tensor powers realized by the existing Oka twist composition, on the
actual m-level node cover. In the level comparison k must be m/n. -/
def tensorLine (m : ℕ+) (k : ℕ) : SheafOfModules.{u} (Y D w htwo hw m).ringSheaf :=
  LocallyRingedSpace.modTwist (SheafOfModules.unit (Y D w htwo hw m).ringSheaf)
    (C D w htwo hw m ^ k)

/-- Actual sheaf isomorphism implementing one additional tensor factor,
using Oka's checked gluing map rather than merely a scalar power identity. -/
def tensorLineSucc (m : ℕ+) (k : ℕ) :
    tensorLine D w htwo hw m (k+1) ≅
      LocallyRingedSpace.modTwist (tensorLine D w htwo hw m k) (C D w htwo hw m) :=
  (LocallyRingedSpace.modTwistFunctorCongr
    (pow_succ (C D w htwo hw m) k)).app
      (SheafOfModules.unit (Y D w htwo hw m).ringSheaf) ≪≫
    ((LocallyRingedSpace.modTwistFunctorCompIso
      (C D w htwo hw m ^ k) (C D w htwo hw m)).app
        (SheafOfModules.unit (Y D w htwo hw m).ringSheaf)).symm

/-- Actual O-linear local tensor frame, with no arbitrary frame choice. -/
def tensorFrame (m : ℕ+) (k : ℕ) (i : ℤ)
    (W : TopologicalSpace.Opens (Y D w htwo hw m))
    (hW : W ≤ GateASourceEtaLevelLine.nodeOpen
      ((T D w htwo hw).R m) ((T D w htwo hw).I m)
      ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m) i) :=
  LocallyRingedSpace.modTwistSectionsEquiv
    (N := SheafOfModules.unit (Y D w htwo hw m).ringSheaf)
    (C D w htwo hw m ^ k) i hW

/-- Actual sheaf local trivialization on the fixed original node open,
obtained from the canonical section frame and its restriction law. -/
def tensorNodeFrameIso (m : ℕ+) (k : ℕ) (i : ℤ) :
    (tensorLine D w htwo hw m k).over
      (GateASourceEtaLevelLine.nodeOpen ((T D w htwo hw).R m) ((T D w htwo hw).I m)
        ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m) i) ≅
    (SheafOfModules.unit (Y D w htwo hw m).ringSheaf).over
      (GateASourceEtaLevelLine.nodeOpen ((T D w htwo hw).R m) ((T D w htwo hw).I m)
        ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m) i) :=
  GateAThetaLine.overIsoOfLinearEquiv _
    (fun W hW ↦ tensorFrame D w htwo hw m k i W hW)
    (fun W W' hW h s ↦ LocallyRingedSpace.modTwistSectionsEquiv_res
      (c := C D w htwo hw m ^ k) (i := i) (hW := hW) h s)

/-- The first tensor factor is the SAME constructed quadratic line, with
its actual Oka cocycle rather than an imported source-line premise. -/
def tensorLineOneIso (n : ℕ+) :
    tensorLine D w htwo hw n 1 ≅
      GateASourceEtaLevelLine.quadraticLine ((T D w htwo hw).R n) ((T D w htwo hw).I n)
        ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) :=
  (LocallyRingedSpace.modTwistFunctorCongr (pow_one (C D w htwo hw n))).app
    (SheafOfModules.unit (Y D w htwo hw n).ringSheaf)

/-- The literal all-level tensor target. No quotient exponent is cancelled. -/
abbrev levelTensorTarget (n m : ℕ+) := tensorLine D w htwo hw m ((m : ℕ)/(n : ℕ))

end Iut.SourceFaithful.GateASourceLineTensorFrame
#print axioms Iut.SourceFaithful.GateASourceLineTensorFrame.tensorLine
#print axioms Iut.SourceFaithful.GateASourceLineTensorFrame.tensorLineSucc

#print axioms Iut.SourceFaithful.GateASourceLineTensorFrame.tensorNodeFrameIso
#print axioms Iut.SourceFaithful.GateASourceLineTensorFrame.tensorLineOneIso
