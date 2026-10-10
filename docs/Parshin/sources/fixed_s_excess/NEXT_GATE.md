# Next research gate — moving-prime excess and genuine one-sided height inequalities

Pinned GitHub state at research start: `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification@6024ed70e7acb42` (main `f1df98525e832`).

## This round closes

* Pairwise disjoint prime supports outside `{2,3,5}` for `(5^N-1,3*5^N+1,2*5^N+1,5^{N+1}+3)`, by six signed resultants `(-4,-3,-8,-1,-4,-1)`.
* Exact exceptional-prime formula for the weighted log size, including LTE terms.
* Published Yu fixed-prime `p`-adic forms theorem gives `S_N=O(log(N+2))`. This input is **external mathematics**, not a new Lean proof.
* Therefore `R_N+E_N=13N log 5 + O(log(N+2))`, with `E_N` from repeated moving primes `q>=7`.
* Exact exterior-power ratio equals `abs(det Petri)`, so pure correlated packet identities add no independent positivity.

## Single high-value mathematical frontier

Derive for some **positive** `eta`:

`E_N <= (13 log 5 - eta) N + O(log(N+2))`, `N >= 1`,

or an unconditional independent height/conductor inequality yielding the original genus-3 hyperelliptic-divisor bound. In this instance the above bound implies `R_N >= eta N - O(log(N+2))`.

Do not claim standard `p`-adic logarithm bounds prove this: Yu constants depend strongly on the varying primes `q`. Do not repackage Petri determinant equalities as inequalities. A conditional Frey, Szpiro or abc comparison must be explicitly labeled conditional.

## Near-term Lean gate (well separated from major math gate)

1. Extend `CompactPlucker.RadicalExcess` with the six Bezout/resultant identities; deduce disjoint support outside S.
2. Derive the exact `S_N` formula, including `v2(5^N-1)=2+v2(N)` and `v3(5^N-1)` by parity.
3. Encode a named external-input interface for Yu 1999, without assuming `S_N <= C log N` as a new axiom or pretending it is kernel-proved.
4. Formally derive the reduction `R_N+E_N=13N log 5+O(log N)` from the proper analytic estimates.
5. Use stable-packet/Deligne metrics only if they supply a **new one-sided** inequality not equivalent to the Petri identity.

## Operational

Review, consolidate and backport into the intended primary Parshin branch after source/axiom audits; no GitHub mutations made by this iteration. Run `verify_radical_excess.py` as arithmetic regression, not as a substitute for Yu's theorem.
