# Reproduction and scope

Python 3.10+ and SymPy suffice:

    python check_frobenius.py
    python check_coefficients.py

The first command reproduces 38 finite specializations at 13 primes, including
four independent plane-source censuses. It makes 467 exact arithmetic assertions.
The second checks 10 rational/integer coefficient identities.

These commands do not prove Roth–Ridout, proper stable reduction, a geometric
cycle identification, or a full stress score. The mathematical division argument,
fixed-stream application, dependencies, and limitations are in RESEARCH_NOTE.md.
The previous exploration is retained only as provenance in inputs/; the new
checker recomputes the output rather than importing that table.

No repository mutation or Lean compilation was performed.
