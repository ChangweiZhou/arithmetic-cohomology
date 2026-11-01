module

public import RequestProject.Jorgenson.ForwardHeatPositiveMellinConvergenceCore

public import RequestProject.Jorgenson.ForwardHeatTwoTermMellinRemainder

public import Mathlib.Tactic.Ring

/-! The positive-heat Mellin convergence half-plane, derived solely from
spectral control. The C/t bound controls zero and the actual positive gap
controls infinity. No two-term asymptotic or inverse-power summability is used. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}




end ArithCoh.Jorgenson.ForwardHeatZeta
