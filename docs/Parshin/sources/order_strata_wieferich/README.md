# Order-stratified radical research package

Current research target: the original genus-three hyperelliptic-height conjectural inequality and the exact four-sequence weighted radical bound for `5^N`.

## Contents
- `ORDER_STRATA_WIEFERICH_ITERATION.md` / `.tex` / `.pdf`: five-page paper-level mathematical iteration.
- `verify_order_strata.py`: exact SymPy arithmetic regression; checkable examples and integer equalities (not universal theorem certification).
- `verification_receipt.json`, `verification_stdout.txt`: execution receipts.
- `NEXT_GATE.md`: single mathematical and geometric acceptance gates.
- `SHA256SUMS.txt`: integrity checksum list (excludes itself and ZIP).

Run `python3 verify_order_strata.py` and compare its receipts. The proof uses published Bang–Zsigmondy and LTE, not a new Lean build. The package has not been pushed to GitHub.
