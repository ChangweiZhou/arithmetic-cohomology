module

public import RequestProject.Jorgenson.ForwardHeatSpectralControlCore
public import Mathlib.Tactic.Ring

/-! Exact original positive-heat identity from the generic spectral trace split.
The positiveHeatFunction definition and generic control remain in their accepted cores. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}

theorem SpectralControl.positiveHeatFunction_eq (S : SpectralControl eigenvalue)
    {t : ℝ} (ht : 0 < t) :
    positiveHeatFunction eigenvalue t =
      ((∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) : ℝ) := by
  have h : spectralTrace eigenvalue t - (Nat.card (ZeroIndex eigenvalue) : ℝ) =
      ∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val) := by
    rw [S.trace_eq_zeroModes_add_positive ht]
    ring
  exact congrArg Complex.ofReal h

end ArithCoh.Jorgenson.ForwardHeatZeta
