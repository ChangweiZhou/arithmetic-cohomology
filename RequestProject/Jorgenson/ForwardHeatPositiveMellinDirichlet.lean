module

public import RequestProject.Jorgenson.ForwardHeatPositiveMellinDirichletCore

public import RequestProject.Jorgenson.ForwardHeatPositiveDirichletSummability
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! The actual positive Dirichlet series is the Gamma-normalized Mellin
transform of the positive heat trace. Inverse-power summability is derived
from heat control in the imported producer, not supplied as a premise. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}





end ArithCoh.Jorgenson.ForwardHeatZeta
