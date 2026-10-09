Parshin / genus-three iteration XXXIX (9 October 2026)
=======================================================

Files:
  parshin_genus3_iteration_xxxix.pdf        7-page research note
  parshin_genus3_iteration_xxxix.tex        editable LaTeX source
  parshin_genus3_iteration_xxxix_verify.py  symbolic + modular sanity checks
  parshin_genus3_iteration_xxxix_handoff.md research and Lean integration handoff

The mathematical advances are exact dyadic field-of-branch-points
splitting and a uniform dyadic stable-boundary bound deduced from the
published ACP tropicalization continuity theorem plus compactness.
The corresponding full Arakelov asymptotic is derived using existing
published constant-Prym, Faltings-Silverman, de Jong and Noether inputs.
It is NOT a new Lean proof, a GitHub commit, a proof of global Parshin,
or a counterexample to original Parshin with archimedean/field terms.

Build: latexmk -pdf -halt-on-error parshin_genus3_iteration_xxxix.tex
Verify: python3 parshin_genus3_iteration_xxxix_verify.py
