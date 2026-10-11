# 10 October 2026 — Ciani three-elliptic-quotient audit

- `CIANI_SKELETAL_AUDIT.md`: the complete strict audit, new enlarged-domain theorem, all-parameter signed metric error, Néron–Hodge reconciliation, and proof-scope ledger.
- `CIANI_SKELETAL_AUDIT.tex`: standalone XeLaTeX source converted from the markdown proof, recompiled twice.
- `CIANI_SKELETAL_AUDIT.pdf`: six-page compiled article.
- `verify_skeletal_audit.py`: **independent** exact rational arithmetic/character verifier, with no geometrical numerical assumptions.
- `audit_results.json`: structured results.
- `ORIGINAL_OCT06_CHECKS_REEXECUTED.txt`: re-execution of the 6 October source checker (36 groups passed). Original `verify_elliptic_quotient_absorption.py` belongs to the user's file Library and is not reproduced here.
- `NEW_CHECKS_EXECUTED.txt`: new independent checks log.
- `SHA256SUMS.txt`: hashes of the deliverables.

Reproduce: `python verify_skeletal_audit.py`; requires SymPy. Rebuild: `xelatex -interaction=nonstopmode -halt-on-error CIANI_SKELETAL_AUDIT.tex` (twice). Branch note on GitHub: `codex/parshin-skeletal-audit-20261010`, draft PR #57 against `codex/parshin-ramification`; the earlier Néron algebra interface is draft PR #52.

**Verification boundary:** Neither checker constructs actual Berkovich skeleta, semistable models, Néron comparison maps or Quillen/Arakelov metrics. The mathematical theorem imports identified, published geometry and classical height inequalities; it is NOT a completed end-to-end Lean formalization. The coefficient-one theorem is proved conditionally on those recognized external theorems, not on uninspected model assumptions.
