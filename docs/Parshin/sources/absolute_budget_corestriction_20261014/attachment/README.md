# Reproduce

Python 3 with SymPy and mpmath:

    python check_global_field_account.py

The main checker needs no external service and performs no expensive integer
factorization. It verifies saved recursive Pocklington certificates, exact
factor products, rational-function identities and integer sign certificates.

`test_factor.py` and `prove_primes.py` document the optional certificate-search
phase; they need not be rerun. Unproved cofactors are deliberately omitted from
field-cost lower bounds. `field_account_results.json` records the exact scope.

Read RESEARCH_NOTE.md before using any arithmetic or geometric conclusion.
No computed quantity is a complete BMY score; no maximal-order discriminant or
Ceresa coefficient is supplied. The preceding source's fixed-place/metric
constant is not evaluated by the finite main-expression checks.
