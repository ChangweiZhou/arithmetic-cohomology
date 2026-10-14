module

public import RequestProject.Jorgenson.ForwardHeatPositiveDirichletSummabilityCore

public import RequestProject.Jorgenson.ForwardHeatPositiveMellinConvergence
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

public import Mathlib.Tactic.Ring

/-! Inverse-power summability from the actual positive heat integral.
Finite partial sums are bounded before any infinite sum/integral exchange;
no ordering, counting asymptotic or Dirichlet summability is supplied. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}


end ArithCoh.Jorgenson.ForwardHeatZeta
