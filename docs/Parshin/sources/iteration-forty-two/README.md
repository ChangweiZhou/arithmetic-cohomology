# Parshin Experiment XLII — executed finite-place stress tests

This package includes an exact computation and an independent checker.

## Run

    python3 -m pip install sympy==1.14.0
    python3 verify_experiment.py
    python3 check_receipt.py

Results:
- parshin_experiment_xlii.pdf (compiled LaTeX research report)
- parshin_experiment_xlii.tex (full proof and limitations)
- exact_receipt.json (node coordinates, Hessians, factorizations, 50 Pratt proofs)
- node_certificates.csv
- exception_contacts.csv
- random_quartic_diagnostics.csv
- verify_experiment.py (28-point degree-27 resultant interpolation and other exact proofs)
- check_receipt.py (independent arithmetic checker)

## Scope

The certification is about *odd-prime stable nodes, finite discriminants and
explicit global number-field discriminants*. The example C_13 still lacks an
actual stable model at 2 and a certified Arakelov self-intersection / Faltings
metric. Consequently neither the full original Parshin inequality nor its
negation has been proved. The random quartic cohort originates from the public
swewers/quartic_reduction_data repository (see LaTeX); no full 82,240-curve
Sutherland database run is claimed.

No GitHub working tree or branch was changed.
