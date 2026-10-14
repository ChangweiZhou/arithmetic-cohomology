module
public import RequestProject.DRR.Divisor.TwistUnitIdealCore
public import RequestProject.DRR.Divisor.InsertionKernelLocalFramesCore

/-! The original Cartier-kernel line statement, using the existing actual
unit-kernel restriction frames. Original immersion and coefficient are retained. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor
variable {X D : Scheme.{0}} (ι : D ⟶ X) (N : X.Modules)

/-- **`N(-D)` is a line bundle** when `N` is and `D` is an effective Cartier divisor. -/
theorem locallyRankOne_twistDown (hI : LocallyRankOne (immersionIdealSheaf ι))
    (hN : LocallyRankOne N) : LocallyRankOne (twistDown ι N) :=
  locallyRankOne_twistDown_of_unitKernelFrames ι N hN
    (locallyRankOne_of_iso (twistDownUnitIso ι) hI)

end ArithCoh.DRR.Divisor
