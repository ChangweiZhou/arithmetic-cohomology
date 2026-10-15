# Reproduce the intrinsic-descent iteration

Requires Python 3.10+ and SymPy. No network, Sage, PARI or Lean is required.

```
python run_checks.py
```

The run verifies the twelve deck transformations and eleven contact Bezout
identities; computes one hyperelliptic and eleven smooth-quartic reduction tests
for each of nine actual parameters; and verifies certified support bounds and
nine negative costed MAIN expressions. It normally takes under one minute.

Read RESEARCH_NOTE.md for the geometric arguments and their scope. In particular:
- the field-of-moduli result is relative to Q(i), not a blanket degree-24 claim
  about every absolute field of definition;
- the intrinsic different argument uses semistability and the actual HSS central
  twist, not inclusion of the norm quadratic field or the chosen reconstruction;
- no exact full BMY score, Arakelov error bound, Ceresa coefficient or new Lean
  verification is claimed.

The result JSON files are reproducible. Decimal logarithms are diagnostics;
the stated signs are verified by exact integer inequalities.
