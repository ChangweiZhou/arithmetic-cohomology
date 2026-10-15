module

public import RequestProject.Faltings.Degenerating.MetricDefectBridge_Lemma3

/-!
# Metric-defect bridge — assembly

Faltings' "Arakelov geometry on degenerating curves" (Crelle 771 (2021))
meets the DRR completion ledger's frontier #4
(`Faltings-correction = c_g + shift`).

## What the paper contributes (proved here)

* `theorem7_formula`, `principal_part_unique`, `delta_bounded_below`:
  Theorem 7's formal content — `δ`'s boundary behavior is pinned up to O(1).
* `separatingNodeData_of`, `loopNodeData_of`: the §7 worked examples.
* `defect_boundary_form`: the defect's exact boundary decomposition.
* `identification_forces_bounded`: NECESSITY — the ledger identification
  forces the paper's explicit boundary terms near `c_g + shift`.
* `shift_unique`: at most one compatible shift.
* `faltings_boundary_via_wentworth`: the paper's `δ` is Wentworth's `δ(M)`.

## What remains (honest)

`FaltingsMetricComparison` — the Arakelov↔Faltings metric comparison — is
NAMED. The paper studies `δ` (Faltings side), not the Arakelov Green
metric. Frontier #4 stays open until that analysis is supplied; the
bridge above is the sharpest true constraint the paper imposes on it.
-/

@[expose] public section

namespace ArithCoh.Faltings.Degenerating.Bridge

/-! The assembly re-exports (via import) the full bridge:
`theorem7_formula`, `principal_part_unique`, `delta_bounded_below`,
`separatingNodeData_of`, `loopNodeData_of` (Lemma 1);
`FaltingsBridgeData`, `faltings_logNorm_boundary`, `defect_boundary_form`,
`FaltingsCorrectionID` (Lemma 2);
`identification_forces_bounded`, `shift_unique`,
`faltings_boundary_via_wentworth`, `FaltingsMetricComparison`,
`frontier4_conditional`, `frontier4_status` (Lemma 3). -/

end ArithCoh.Faltings.Degenerating.Bridge
