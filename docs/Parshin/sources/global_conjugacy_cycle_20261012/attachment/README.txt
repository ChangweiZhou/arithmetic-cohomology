Read RESEARCH_NOTE.md first. All calculations use exact SymPy arithmetic.
Run from this directory:
  python check_conjugacy.py
  python raw_conjugacy.py
  python check_cycle_algebra.py

These scripts verify the source-preserving order-three transformation, both
primitive and raw HSS square witnesses, reappearing 89-ramification and cycle
projector coefficients. No network, PARI, Lean or repository write is required.

The note proves field-conjugacy and the bound on the specified degree96 towers
using these identities and the repository's already completed field inventory.
It constructs the cycle-level projector using the standard Chow-Kunneth theorem;
the scripts do not establish geometric Chow identities or evaluate cycle heights.
The extra Prym divisor used for the elliptic-point test is an explicit remaining
construction task, not an assumed result for the current surface.
