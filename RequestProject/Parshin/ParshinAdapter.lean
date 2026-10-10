module

public import RequestProject.Parshin.ExternalInputs
public import RequestProject.Parshin.Multipoint
public import Mathlib.Tactic.Linarith

/-!
# Adapter: discharging the Parshin consumer hypotheses (M1)

This is the ONE adapter module for the DRR–Parshin roadmap milestone M1.
From a `StableArithmeticCurve` (actual data) and its `ExternalInputs` (cited),
it discharges the three hypothesis shapes the existing Parshin consumers take:

* `hnoether`: `ArithCoh.Parshin.noether g h e Δ δ` (15 consumer files,
  e.g. `Multipoint.lean`, `MultipointAnalysis.lean`) — via `arithmetic_noether`.
* `hmodular`: `18 * h = 2 * I + 2 * D - S`, and the ledger form
  `12 * h = W + D + d` (`IterationEighteen/ArithmeticLedger.lean`) — via
  `petri_modular_ledger` and the `d`-form of (N).
* `SameMetricLedger`: the metric ledger is SHARED — the archimedean correction
  `d` in the ledger form is determined by the SAME `δF` as in (N). One metric
  ledger, used consistently; no mixing of normalizations.

The ~84 consumer files are NOT edited; they apply these discharge theorems
to their hypotheses.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ArithCoh.Parshin

/-- Discharge `noether` for the Multipoint consumers:
from actual curve data + inputs, `12 * hF = W + Dthick + δF - 4 * g * log (2π)`. -/
theorem discharge_noether (X : StableArithmeticCurve) (E : ExternalInputs X) :
    noether (X.genus : ℝ) E.hF E.W (Dthick X) E.deltaF :=
  arithmetic_noether X E

/-- Discharge `hmodular` for the IterationEighteen consumers (genus 3,
non-hyperelliptic): `18 * hF = 2 * Ind + 2 * Dthick - S`. -/
theorem discharge_modular (X : StableArithmeticCurve) (E : ExternalInputs X)
    (hg3 : X.genus = 3) (hnh : X.nonhyperelliptic) :
    18 * E.hF = 2 * E.Ind + 2 * Dthick X - E.S :=
  petri_modular_ledger X E hg3 hnh

/-- The Noether identity in the IterationEighteen ledger shape:
`12 * h = W + D + d` with `d := δF - 4 * g * log (2 * π)`. -/
theorem discharge_noether_ledger (X : StableArithmeticCurve)
    (E : ExternalInputs X) :
    12 * E.hF = E.W + Dthick X
      + (E.deltaF - 4 * (X.genus : ℝ) * Real.log (2 * Real.pi)) := by
  linarith [arithmetic_noether X E]

/-- SameMetricLedger: the archimedean correction `d` in the ledger form is
determined by the SAME `δF` appearing in (N). One metric ledger, used
consistently across (N) and (M); the normalization cannot be mixed. -/
theorem same_metric_ledger (X : StableArithmeticCurve) (E : ExternalInputs X) :
    ∃ d : ℝ, d = E.deltaF - 4 * (X.genus : ℝ) * Real.log (2 * Real.pi)
      ∧ 12 * E.hF = E.W + Dthick X + d :=
  ⟨_, rfl, discharge_noether_ledger X E⟩

end ArithCoh.Parshin
