# Reproduce the level-three / inertia / power-approximation iteration

Read `RESEARCH_NOTE.md` for the proofs, input geometry, and precise limitations.

Run from any working directory:

```sh
python -B run_checks.py
```

Tested with Python 3.13.5 and SymPy 1.14.0. Standard-library modules and SymPy are
sufficient. There is no network use, Sage/PARI dependency, new Lean invocation,
or external primality/factorization service in the checkers.

The checker preserves all rational coefficients, exact modular arithmetic and
full-integer valuations. `partial_small_*.json` contain factor/cofactor inputs;
all products and every prime actually used in a lower bound are checked. Large
unproved cofactors are deliberately omitted, not assumed prime or squarefree.

Files:

- `check_modular_bridge.py`: Hesse and auxiliary-elliptic identities and finite
  projective SL2(F3) action.
- `check_inertia_account.py`: actual HSS twist orders, new coefficient table and
  normalization algebra. Proper stable models and the inertia interpretation
  are written geometric arguments in the note, not consequences of matrix tests.
- `check_power_streams.py`: thirteen globally power-constrained rational
  approximants, exact root intervals/congruences and partial cost accounts.
- `small_power_candidates.py`: deterministic smaller square-parameter controls.
- `check_small_stress.py`: three new full-moduli targets, exact twelve-conjugate
  type tests, certified partial cost and exact negative-main-expression signs.
- `inputs/`: prior actual HSS evaluators and rational functions, not new claims.
- `PROVENANCE.json`, `MANIFEST.json`: source provenance and file hashes.

`run_checks.py` checks the initial manifest and compares the five regenerated
JSON outputs byte for byte. Decimal logs are diagnostics. There is no complete
numerical Arakelov score or effective BMY rejection in this package.
