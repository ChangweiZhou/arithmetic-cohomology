# Primitive-order strata and intrinsic Wieferich excess

This iteration separates exact multiplicity accounting from the unproved proportional saving. It uses the actual natural sequence `5^N-1`, actual prime-factorization support, and `orderOf (5 : ZMod q)`. No result about a genus-three stable family or its metrics follows from this arithmetic iteration.

## Results and hypotheses

`OrderStrataWieferich.Valuations.period_lte` internally derives odd-prime LTE for any positive period `d` prime to `q`. `Orders.order_periods` obtains the two divisibilities `d | N` and `d | q-1` from the actual residue-field order. `Orders.order_lte` therefore proves

```
v_q(5^N-1) = v_q(5^ord_q(5)-1) + v_q(N).
```

`Actual.movingSupport`, `intrinsicExcess`, and `indexExcess` are finite sums over the actual nonexceptional prime support of `5^N-1`. `actual_excess_split` identifies the existing `CompactPlucker.repeatedExcess` with their sum; `actual_index_bound` proves `0 <= indexExcess N <= log N`.

`Criteria.actual_square_criterion` proves the actual divisibility equivalence

```
q^2 | 5^N-1 <-> q | N or q^2 | 5^(q-1)-1
```

for prime odd `q`, `q` not dividing 5, nonzero `N`, and `q | 5^N-1`.

`Bound.explicit_radical_bound` derives, without Yu or Zsigmondy input,

```
2 N log 5 - 2 intrinsicExcess N - 4 log N - 2 log 15
  <= CompactPlucker.weightedRadical N.
```

It uses internal 2/3-adic LTE, prime-factor log accounting, the elementary first-factor size estimate, and nonnegativity of the three additional radical contributions. `Criteria.actual_saving_to_radical` reduces a positive linear radical bound to an independent proportional bound on intrinsic excess. The latter is an explicit hypothesis, not a new theorem. `Ledger.necessary_excess` retains all lower order terms in the converse obstruction.

`Primitive.divisor_log_pairing` internally proves `2 sum_{d|N} log d = card(divisors N) log N`. `primitive_divisor_sum` forces distinct primes using their actual orders. `divisor_sensitive_bound` proves the coarse Theorem A inequality **conditional on `PrimitiveOrderInput`**. That ordinary theorem argument requests primes of exact order `d >= 3`, outside `{2,3,5}`, with size at least `d+1`. Its Bang–Zsigmondy producer is not formalized here. No new axiom is declared. The refinement A+, primorial/PNT corollary and asymptotic limit notation are not claimed as Lean results.

## Verification boundaries

The supplied archive is preserved byte-for-byte in `sources/order_strata_wieferich`. The supplied Python verifier runs from a byte-identical temporary copy so its output receipt does not overwrite the supplied archive. Its 16 first-factor samples, seven four-factor samples, order-lifting example at 7 and Wieferich example at 20771 are finite regression checks. Integer/order checks are exact; logged real inequalities use floating point. These checks do not prove a universal arithmetic theorem.

The focused checker audits every originating declaration, including generated auxiliaries, checks the entire local import closure for proof escapes, and freezes source/configuration/compiler/archive hashes. The compiler cap and thread limits are unchanged. Final focused audit: **3,124 jobs; 52 originating declarations across seven producers; 22-file local import closure; only `propext`, `Classical.choice`, `Quot.sound`; zero proof escapes; source/config/compiler/archive hashes unchanged**. The supplied regression passed on 16 first-factor samples and seven four-factor samples. See the accompanying verification receipt and focused build log.

## Open arithmetic gate

Neither a uniform `intrinsicExcess N <= (1-epsilon) N log 5` nor an independent aggregate saving from all four factors is proved. Thus this iteration does not prove an unconditional positive linear weighted radical bound, a global stable-height comparison, or arithmetic BMY/abc. The mathematical value is the exact localization of the one-factor obstruction and explicit conditional interfaces, rather than a new unconditional coercivity estimate.
