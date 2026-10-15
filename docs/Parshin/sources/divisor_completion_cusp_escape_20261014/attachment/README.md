# Reproduce this iteration

Python 3 with SymPy and mpmath:

```
python check_divisor_completeness.py
python check_global_norm.py
python check_escape.py
python check_current_row.py
```

The supplied input scripts and formulas are preserved from prior user packages;
only gluing_formula.py and gluing_variants.json are imported by the new checks.
No network connection, Sage installation, Lean build or GP installation is
required. All exact checks use rational/Gaussian arithmetic. Reported real
logarithms are diagnostics, not certified BMY values.

Read RESEARCH_NOTE.md for the stable-geometric proof, the finite-exceptional-set
qualification, the new common-field relative gain, and what remains unproved.
