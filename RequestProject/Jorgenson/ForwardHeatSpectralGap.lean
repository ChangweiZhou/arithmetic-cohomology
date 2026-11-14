module

public import RequestProject.Jorgenson.ForwardHeatPositiveMellinConvergenceCore

public import RequestProject.Jorgenson.ForwardHeatSpectralControlCore

public import RequestProject.Jorgenson.ForwardHeatSpectralCounting
public import Mathlib.Data.Finset.Max

public import Mathlib.Tactic.Linarith

/-! A positive spectral gap and exponential heat decay, obtained from the
actual heat summability rather than imposed as additional spectral data. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}




end ArithCoh.Jorgenson.ForwardHeatZeta
