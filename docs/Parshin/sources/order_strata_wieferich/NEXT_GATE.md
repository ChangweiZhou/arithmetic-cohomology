# Next research gate — beyond Wieferich/order bookkeeping

**Frozen original target:** general height of genus-three hyperelliptic divisor vs stable reduced node count, delta-infinity, and discriminant; or, for the exact `5^N` test family, unconditional `R_N >= cN`.

## Accomplished this iteration

- New universal unconditional bound `R_N >= tau(N) log N - 2 log 2`, refined for odd divisors.
- Exact split of all nonexceptional repeated prime exponents in `5^N-1` as a base-5 Wieferich excess `W_5(N)` plus an index-lift excess `J_5(N) <= log N`.
- Explicit inequality `R_N >= 2N log 5 - 2W_5(N) - 4log N - 2log 15`.
- Necessity: `R_N=o(N)` forces `W_5(N)>=(1-o(1))N log 5`.
- Finite exact tests include `N=42` (index lift) and `q=20771` (genuine Wieferich square).

## Single non-circular arithmetic acceptance criterion

Derive a genuinely unconditional **positive proportional saving**
`W_5(N) <= (1-epsilon) N log 5` for all sufficiently large `N`, OR derive a more economical aggregate inequality for the three additional linear factors. Existing Stewart–Yu estimates do not provide a proportional saving. No external lemma about prime sizes or p-adic valuations should be assumed to give it without proof.

## Parallel geometric acceptance criterion

Produce a **globally defined** adelic determinant/height object from the existing stable packet, with a proved *one-sided* comparison and all plane-to-stable, residue/codifferent, Hodge, and archimedean costs. Do not treat primitive local minors as a global bound.

## Stop conditions

- Another exact formula `R_N=13Nlog5-E_N+O(log N)` is not progress unless it bounds `E_N`.
- Another Plucker identity is not progress unless it adds independent positivity.
- Results for thickness `D` are not claims about the original reduced node count `R`.
- The `2026` parametric-recurrence paper's excluded hypotheses must not be bypassed when specializing to two-term fixed-base sequences.

No Lean build, GitHub mutation or universal radical theorem is certified by the supplemental finite arithmetic verifier in this folder.
