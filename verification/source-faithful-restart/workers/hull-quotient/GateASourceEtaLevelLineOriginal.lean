import GateASourceEtaLevelLine

/-! Exact comparison with the original marked-level quadratic line.
Separated from the generic actual all-level sheaf construction so a
concrete carrier conversion cannot trigger a long downstream error cascade.
This target is source-only and has NOT been checked. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateASourceEtaLevelLine

/-- At the original marked level this construction is literally the already
    checked quadratic line, not a replacement with only matching transition values. -/
theorem quadraticLine_original (D : Iut.InitialThetaData.{u})
    (w : NumberField.FinitePlace D.Kt) (htwo : Iut.TwoTorsionRational D)
    (hw : Iut.IsBadK D w) :
    quadraticLine (ActualNativeTateBase.Integers D w) (ActualNativeTateBase.maximalIdeal D w)
      (ActualNativeTateBase.parameter D w htwo hw) (ActualNativeTateBase.parameter_mem D w htwo hw) =
      GateAThetaLine.quadraticLine D w htwo hw := rfl

end Iut.SourceFaithful.GateASourceEtaLevelLine
#print axioms Iut.SourceFaithful.GateASourceEtaLevelLine.quadraticLine_original
