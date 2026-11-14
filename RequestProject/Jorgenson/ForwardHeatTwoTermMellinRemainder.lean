module

public import RequestProject.Jorgenson.ForwardHeatTwoTermMellinRemainderCore

public import RequestProject.Jorgenson.ForwardHeatTwoTermExpansionRemainderCore

public import RequestProject.Jorgenson.ForwardHeatPositiveMellinConvergenceCore

public import RequestProject.Jorgenson.ForwardHeatPositiveFunctionIdentityCore

public import RequestProject.Jorgenson.ForwardHeatSpectralControlCore

public import RequestProject.Jorgenson.ForwardSquarePositiveHeatDefinitionsCore

public import RequestProject.Jorgenson.ForwardHeatSpectralGap
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Normed.Group.FunctionSeries

public import Mathlib.Tactic.Ring

/-! The genuine regularized heat function for a two-term expansion.
Only the positive spectrum remains after subtracting the finite zero modes.
The finite cutoff is retained explicitly. Spectral control and the positive
gap give local integrability and exponential decay, while the given positive
power remainder gives holomorphy of its Mellin transform across zero. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}












end ArithCoh.Jorgenson.ForwardHeatZeta
