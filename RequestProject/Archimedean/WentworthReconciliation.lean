module

public import RequestProject.Archimedean.WentworthReconciliation_Lemma1
public import RequestProject.Archimedean.WentworthReconciliation_Lemma2
public import RequestProject.Archimedean.WentworthReconciliation_Lemma3

/-!
# Wentworth reconciliation (assembly)

Thin assembly for the second Wentworth worker's slice. The work is split
(divide-and-rule) into small lemma files, each verified independently:

- `WentworthReconciliation_Lemma1`: Lemma 4.1's scaling law, the three BGS
  normalization sources (21)/(ii)/(iii), and Lemma 4.1 at `c = 1/2`.
- `WentworthReconciliation_Lemma2`: the Gillet–Soulé reconciliation derived
  from the three sources, with the per-source shift decomposition.
- `WentworthReconciliation_Lemma3`: the sign-convention ledger, the
  `(1−g)`-propagation of the `4·log(2π)` shift, and Proposition 3.3 in
  Remark 3.4 form.

This file only imports them and states the master reconciliation theorem.
All `a(g)` definitions are imported from `WentworthConstants`, never
redefined.
-/

public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

/-- Master reconciliation: from the three-source comparison identity, the
Gillet–Soulé constant equals Deligne's constant plus the three sources'
contributions, and the BGS Laplacian scaling is consistent with (21). -/
theorem master_bgs_reconciliation (ζd : ℝ) (g : ℕ)
    (h : bgsIdentityComparison ζd g) :
    gilletSouleAg ζd g
      = deligneAg ζd g
        + bgsShift_laplace g + bgsShift_detstar g + bgsShift_metric g := by
  have h1 := gillet_soule_via_sources ζd g h
  have h2 := bgs_shift_sum ζd g h
  linarith

/-- The sign ledger is consistent with the reconciliation: converting the
addendum convention to Jorgenson's flips the sign of `a(g)` at every genus,
while the Gillet–Soulé shift is convention-independent. -/
theorem ledger_consistent_with_reconciliation (ζd : ℝ) (g : ℕ)
    (h : bgsIdentityComparison ζd g) :
    agOf .Jorgenson ζd g + gilletSouleAg ζd g
      = -(agOf .Addendum ζd g)
        + deligneAg ζd g
        + bgsShift_laplace g + bgsShift_detstar g + bgsShift_metric g := by
  have h1 := conv_ag_jorgenson_addendum ζd g
  have h2 := master_bgs_reconciliation ζd g h
  linarith

end ArithCoh.Archimedean.Wentworth
