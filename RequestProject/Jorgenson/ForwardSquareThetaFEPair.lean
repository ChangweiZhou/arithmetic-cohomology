module

public import RequestProject.Jorgenson.ForwardSquareThetaFEPairCore
public import RequestProject.Jorgenson.ForwardSquareGaussianExpansion
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uncompiled actual square-theta functional-equation pair. Every field is
constructed from the accepted Gaussian lattice sum, Poisson reciprocity and
exponential tail. The completed Mellin function then comes from Mathlib's
existing analytic construction. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardThetaGaussian
end ArithCoh.Jorgenson.ForwardThetaGaussian
