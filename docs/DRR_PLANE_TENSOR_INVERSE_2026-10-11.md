# DRR CP2: invertible full-tensor transport for an equation-unit change

**Branch**: codex/drr-branch, 2026-10-11. **Lean status**: source candidate, not yet kernel checked.

## New producer

`PlaneSeparateAdjunctionTensorEquiv.lean` builds on the actual tensor frame of the
original adjunction input for the two *distinct* quotient hypersurface presentations
`R[X,Y]/(F)` and `R[X,Y]/(w F)`, where `F` is regular and `w` is an ambient unit.
The previous module `PlaneSeparateAdjunctionTensor` already defined the full original
tensor transport, which in the original normalized frames has coefficient
`w_bar^(-1) * quotientIdentification(-)`; it did **not** establish invertibility.

Here the inverse is constructed explicitly using the inverse of the existing
`PlaneResidueNaturality.quotientIdentification` and the actual `inputFrame`:

    frame_new(T_inverse(z)) = q^(-1)(w_bar * frame_old(z)).

No smoothness/derivative-unit assumption is used for the tensor isomorphism:
regularity of F suffices. The two inverse identities hold on **all elements**
of the original tensor module, not just pure tensors. Consequently
`tensorTransportAddEquiv` is an actual additive equivalence; the forward and
inverse semilinearity laws use the genuine quotient algebra equivalence q.

On smooth derivative charts, the independently constructed Kähler comparison
is already an equivalence. The `adjunctionTransport_inverse_all` endpoint
identifies the inverse original plane adjunction square, and
`tensorTransport_eq_adjunction_conjugation` proves the normalized full-tensor
transport is exactly the conjugation of the two existing original adjunction
maps by the true Kähler equivalence. This identifies, rather than postulates,
the local map needed for future descent.

## Source and verification limits

The source introduces NO axiom, `sorry`, `admit`, abstract MumfordIso, or
arithmetic-degree premise. The companion axiom audit is UNEXECUTED.

The local algebraic regression tests the exact inverse, additivity, original
factorization, both semilinearity laws, and inverse smooth-adjunction
normalization in 30,000 rational dual-number examples with nonconstant ambient
polynomial units, plus 608 finite-field cases. It passed, but is **not** a
Lean compilation or semantic verification of the sheaf assertion.

The environment lacks Lean/Lake and the pinned Mathlib cache. To avoid
GitHub Actions budget use, no remote build was triggered.

## Correct critical path

1. Run the dedicated `plane` focused gate on a checkout with Lean 4.28:
   `python3 scripts/verify_drr_cp2.py --family plane --timeout 300`.
2. Repair the FIRST actual Lean error in import order before further CP2
   formalization, then run the corresponding `#print axioms` audit.
3. Prove the strict two-unit *full-tensor* cocycle, including its actual
   quotient equality/reassociation and compatibility on singular charts;
   then address general étale chart overlaps and the global lci sheaf.
4. Construct the canonical generic Mumford comparison section and its exact
   node/discriminant orders; only afterwards address the genuine Quillen/
   Deligne/Faltings metrics and arithmetic-degree identity.

Nothing here establishes global Mumford/DRR or analytic normalization.
