import FaltingsRRActualResidueFrameTransport

noncomputable section
local macro "residueChartRestrictGeneratorNative%" : term => do
  let n := Lean.mkPrivateNameCore `rr.FaltingsRRActualResidueFrameTransport
    `ArithCoh.Faltings.RiemannRochConstruction.FrameTransport.residueChartRestrictGenerator
  `(@$(Lean.mkIdent n))
namespace ArithCoh.SerreLambda
abbrev serreChartRestrictIso_generator := residueChartRestrictGeneratorNative%
end ArithCoh.SerreLambda
local macro "residuePullbackLocalFrameUnitNative%" : term => do
  let n := Lean.mkPrivateNameCore `rr.FaltingsRRActualResidueFrameTransport
    `ArithCoh.Faltings.RiemannRochConstruction.FrameTransport.residuePullbackLocalFrameUnit
  `(@$(Lean.mkIdent n))
namespace ArithCoh.SerreLambda
abbrev serrePullbackLocalFrame_unit := residuePullbackLocalFrameUnitNative%
end ArithCoh.SerreLambda
