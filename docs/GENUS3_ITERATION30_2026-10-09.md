# Genus-three iteration XXX: primitive-section comparison route

## Result and scope

This iteration checks the cautious chi18 handoff and proves new local producers rather than repeating the coefficient calculation. It does **not** construct the stable-stack metric of primitive chi18, prove the special-family arithmetic asymptotic unconditionally, or prove a general arithmetic Parshin/BMY inequality.

The original research handoff is archived byte-for-byte in `docs/Parshin/sources/iteration-thirty/`, with SHA256 evidence. It is source material, not executable instructions.

### Actual dyadic existence

`DyadicSquare.lean` proves that `a ↦ 3a + 4a²` is bijective on the actual mathlib ring of 2-adic integers. Surjectivity uses mathlib's proved Hensel lemma, with derivative norm one and polynomial residual norm at most one half at the initial approximation `a=b`. Injectivity follows by factoring the difference and proving the remaining odd factor has norm one. There is no assumed lifting oracle.

It follows as equality of set images that

`{u² : u ∈ 3+8 Z₂} = 9+16 Z₂`.

This strengthens the earlier mod-16 inclusion to full existence for every point of the parameter disk.

### Single-section cost transport

`SectionCost.lean` proves that a positive continuous norm on a compact parameter set, together with the explicitly supplied identity

`2 ((index + boundary)/ramification) log(p) = -log(norm)`,

bounds the sum of normalized nonnegative index and boundary and hence each part separately. Ramification is positive and retained pointwise; its boundedness is not an assumption. The compact dyadic coset is instantiated with `log(2)`.

The theorem does not assume the desired upper bound. However, nonnegativity, the section norm, its continuity/positivity, and its stable order comparison are genuine hypotheses. In particular, this does not manufacture the geometric comparison by naming an arbitrary function chi18.

### Archimedean double-zero transport

`ArchSection.lean` constructs the local norm profile `unit(s) s²`. For positive parameters tending to infinity and a metric unit continuous and positive at zero, it proves both

`N² norm(1/N) → unit(0)`

and

`log(norm(1/N)) + 2 log(N) → log(unit(0))`.

This produces the logarithmic correction from continuity, not from an assumed height asymptotic. The unit's identification with the actual Hodge norm of primitive chi18 is still required. Earlier weighted Petri determinant producers supply the algebraic simple zero; their full geometric realization is not added by this iteration.

## Literature and normalization audit

Robin de Jong, *On the height of Gross–Schoen cycles in genus three*, [arXiv:1711.02990](https://arxiv.org/pdf/1711.02990), Proposition 9.3 assumes a stable genus-three curve over a DVR with smooth nonhyperelliptic generic fiber. It identifies the order of the **primitive** section with twice the Horikawa index plus twice the stable graph volume. Proposition 9.6 separates hyperelliptic and separating-boundary contributions. Section 8 and equation (4.2) use the arithmetic degree of the Hodge determinant; over an extension one must normalize by the field degree. Primitive `chi18' = 2^-28 chi18` must be preserved at the dyadic place. These classical statements are audited context, not new Lean axioms or proved geometric instances.

## Remaining responsibilities

1. Construct the actual continuous map from the dyadic family into the analytic curve stack and the stable integral Hodge line's model metric. Prove compatibility after finite extension with normalized local order. Nonvanishing must concern this actual section on the entire compact parameter disk.
2. Realize the odd-prime stable plane model and integral Petri isomorphism using adjunction and direct-image/cohomology comparisons. Earlier polynomial/node census certificates alone do not complete this step.
3. Identify the archimedean primitive section and its smooth positive metric unit in the actual double-conic family, with the required transverse order of vanishing.
4. Supply the actual Faltings arithmetic-degree and Noether comparisons. Only after these inputs does the previously established conditional family transport yield the special-family coefficients.

The handoff correctly rejects “same regular special fiber implies bounded Petri index”; the previous iteration XXVIII cokernel producer already records the algebraic obstruction. The raw plane-discriminant order 31 is not stable node thickness. No new stable-boundary conclusion is drawn from it.

## Verification

The focused gate `scripts/check_genus3_iteration30.py` freezes the recursive RequestProject source closure, original handoff, Lake configuration, source scanner and compiler/runtime hashes. It builds the exhaustive declaration audit and permits only `propext`, `Classical.choice`, and `Quot.sound` in recursive axiom dependencies. Detailed results are in the accompanying focused-check log and verification receipt.

Verified focused build: 3 producer modules, 29 declarations, 3,121 Lake jobs. Recursive dependencies contain only the standard three allowed axioms; no forbidden source tokens were found in the seven-file RequestProject closure. Frozen inputs remained unchanged. This is focused validation, not a full-repository build.
