# Summary of changes for run 89b39493-80e8-463e-a50b-c44bacf598b9
I continued the IUT project. **Corollary 3.12 and the abc conjecture are still unproved**, and nothing here claims them. In the Properties table, `Iut.Cor312VariantHolds` is marked open.

**Compiling and dependencies**
- **Fix:** `Iut/Anabelian/Genuine/Theory.lean` no longer compiled because two declarations (`pi1EquivC_mk`, `pi1EquivC_eq_canonical`) needed decidable equality. I added `open scoped Classical in` before each; no statement changed.
- **Missing package:** `weil-curves` could not be downloaded here (no network access). Only `Iut/Reconstruction/Uchida/FunctionField.lean` uses it, so **that one file was not compiled here**. To build everything else, I pointed the dependencies at local copies and stubbed `weil-curves`, without changing the lakefile or manifest.
- **Builds:** every other `Iut` module, plus `Iut4Sec1` and the `Comparator` challenge/solution files, built with no errors or warnings.
- **Axiom check:** the 18,004 public `Iut` declarations checked (`FunctionField` excluded) use only `propext`, `Classical.choice` and `Quot.sound`. So does `Iut.abc_of_cor312Variant`, which shows that the Cor 3.12 variant would imply the formal-conjectures `ABC`; it is only that implication, not a proof of abc. The challenge file's statement-only theorem still contains `sorry`, as designed.
- **Not checked by the standard script:** `scripts/audit_axioms.sh` still fails at `lake build Iut` because of the missing package; the counts above come from a separate check of the `Iut` root without `FunctionField`.

**New verified results** (in `verification/source-faithful-restart/workers/shifts-she/ActualOriginalThetaDivisionChart*.lean`)
- **Normalization chart:** `chartEquiv` is a \(k\)-algebra isomorphism between the original curve's coordinate ring localized at \(\Psi^2_N\) and the actual normalization ring. The previous status notes listed this chart as an open input.
- **Coordinates:** `chartEquiv_x` and `chartEquiv_y` show the chart sends X and Y to the actual division coordinates.
- **Supporting facts:**
  - \(x_G = \Phi_N(x(Q))/\Psi^2_N(x(Q))\)
  - \(\Phi_N\) and \(\Psi^2_N\) are coprime (`isCoprime_Φ_ΨSq`)
  - \(x(Q)\), \(y(Q)\) and \(\Psi^2_N(x(Q))^{-1}\) are integral over \(k[x_G]\)

  All contain no `sorry` and use only the standard axioms.
- **Still open:** geometric connectedness and the arithmetic/tempered exact sequence.

**Older draft files**
- Many draft files were written for an older version of the project's interface. I updated 92 of them by renaming only; no statements were changed and no `sorry` or axioms were added.
- **Result:** 125 now compile with no `sorry` (up from 121). 7 still fail because the interface changed more deeply, and 130 fail because something they import fails.
- **Saved certificates:** stored certificate hashes for the edited files no longer match.
- Details are in `verification/source-faithful-restart/PORT_TO_CURRENT_IUT_2026-10-20.txt`.

`IUT_WORK_SNAPSHOT.md` has a new section dated 2026-10-20 summarizing all this, and the Properties table lists these results with their status. All work is committed and pushed.