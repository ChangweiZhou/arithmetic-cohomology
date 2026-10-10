# Correlated Pluecker cancellation -- deliverables

Pinned GitHub research branch: `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification@a009fce554a839`.

- `PARSHIN_CORRELATED_WEDGE_ITERATION.md`: mathematical theorem, explicit proof, limitations and next acceptance condition.
- `PARSHIN_CORRELATED_WEDGE_ITERATION.tex`: editable paper source.
- `PARSHIN_CORRELATED_WEDGE_ITERATION.pdf`: typeset 5-page paper, compiled using XeLaTeX and inspected after rendering.
- `verify_correlated_wedge.py`: fully reproducible exact SymPy plus numerical NumPy checks.
- `verification_receipt.json`: PASS receipt and numerical table. This is *not* a Lean audit.
- `NEXT_GATE.md`: repo integration / Lean handoff with explicit stop conditions.
- `SHA256SUMS.txt`: exact hash manifest for all items above.

To verify: `python verify_correlated_wedge.py`; then `sha256sum -c SHA256SUMS.txt`.

**New result:** With the specified standard Fubini--Study/coordinate normalization, the full exterior-power Pluecker ratio for 12 Picard evaluation points has the exact positive limit `1/1728`. With the ordered-minor enumeration in the existing repository, the corresponding limit is `sqrt(5)/5184`. The result does *not* solve the original arithmetic hyperelliptic-height or radical inequality.

No GitHub push or fresh Lean build was performed.
