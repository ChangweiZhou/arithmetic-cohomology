# Genus-three iteration XXXI: radical stress tests

This iteration formalizes the relevant new elementary mechanisms in the supplied stress-test note and source package. It distinguishes multiplicity cost from distinct-prime cost throughout. It does not assert an actual conductor comparison, close a global height theorem, or construct a counterexample to Parshin's full formulation.

## Actual radical and infinite Pell saving

`Radical.lean` defines `radicalFrom q n` as the product of the distinct prime factors of the natural number `n` which are at least `q`. It proves positivity, divisibility into `n`, the bound by `n` for nonzero `n`, and invariance under squaring. Thus the crucial loss of multiplicities is proved for an actual finite prime product, not an abstract cost function with desired inequalities supplied as assumptions.

For every natural-number solution `t²+1=2s²` with `s≥5`, and **every** threshold `q`, `pell_reducedCost_bound` proves the explicit uniform estimate

`reducedCost q s ≤ 20 log(s) + 6 log(2) + 7 log(3)`.

The four positive factor values are `2s²-1`, `s²-1`, `2s²-3`, and `1+2s²`, with weights 6,1,4,2. These are the absolute integer factor values in the note's range. The proof uses `2s²-1=t²`, actual square-invariance of the radical, `t≤2s`, and upper bounds `3s²` for the other factors. There is no assumed radical bound or unproved Diophantine input.

`PellFamily.lean` constructs the sequence from `(s,t)=(1,1)` by `(s,t) ↦ (3s+2t,4s+3t)`. It proves the negative Pell equation, positivity, strictly increasing s-coordinate, infinitely many distinct parameters, and the radical estimate for every term after the initial singular parameter.

`PellResidue.lean` proves the period-12 equality of both coordinates modulo 72 for every index. Consequently the subsequence with indices `12n+1` has `s≡5 mod72` and still contains infinitely many distinct parameters. This is a universal congruence proof, not a check of twelve samples.

## Multiplicity cost remains different

`Thickness.lean` defines the logarithmic cost of the full four-factor product. For all `s≥5` it proves

`26 log(s) - 13 log(2) ≤ factorThickness s ≤ 26 log(s) + 13 log(3)`.

For every Pell solution in that range, the combined theorem gives

`factorThickness s - reducedCost q s ≥ 6 log(s) - 19 log(2) - 7 log(3)`.

These bounds prove the asserted slope distinction at the level of actual integer factors. They do not identify either expression with the stable boundary or the reduced singularity cost of an arithmetic surface. In particular, an **upper** radical estimate does not provide a conductor lower bound or a counterexample to a global inequality.

## Factor support and fixed-prime algebra

`FactorSupport.lean` proves all six pairwise noncollision statements directly from binomial identities over any field in which 2 and 3 are nonzero. This gives the intended exclusion in characteristics at least five without replacing a polynomial certificate by a hypothesis about disjoint supports.

The same module proves that the octic `u⁸+u⁴+1` and its derivative have no common zero over those fields. The symmetric reciprocal chart has the same polynomial. This supplies actual affine critical-point exclusion at the fixed prime five; properness, flatness, smoothness of the weighted family, and its relative genus remain separate geometric constructions.

It also proves the exact reciprocal-parameter identity for the displayed plane-discriminant **candidate**, including the `s²⁸` factor obtained from degree-27 homogeneity. Identifying that candidate with the chosen primitive resultant is not asserted.

The corrected `n=2` quartic identity and the earlier presented Petri cokernel are already available in previous iterations and are not duplicated here.

## Sharp mixed-graph algebra, conditional metric interpretation

`MixedGraph.lean` proves the exact completion of the square for positive real thicknesses, the bound

`mixedBudget(a,b) ≥ (5/2268)(a+b)`,

and sharpness at the ratio `a:b=1:8`. A transfer theorem derives the same bound for `order/18-lambda` from an explicitly supplied order lower bound and lambda formula; the geometric quantities are not silently defined to equal the desired expressions.

The applicability audit uses Robin de Jong, *On the height of Gross–Schoen cycles in genus three*, [Lemma 11.3 and its proof](https://arxiv.org/pdf/1711.02990). The stated graph consists of two elliptic components meeting at two nodes. The proof combines the primitive-section order bound with the specific graph's lambda formula. This controls a Gross–Schoen local budget, not an upper bound on arithmetic self-intersection. These geometric identifications are context and hypotheses, not new Lean axioms.

## Independent source checks and limits

The original TeX, supplied verification script and README are archived with SHA256 checksums. The script was inspected and run in the existing SymPy runtime. Its polynomial degree/leading coefficient, six resultants, corrected quartic sign, small-prime valuation samples, congruence samples and seven factorization diagnostics all reproduced successfully. Its numerical table and sampled valuations are **not** promoted to universal Lean theorems. The full six resultant equalities and universal small-prime valuation formulas are not new Lean results in this iteration; the needed pairwise exclusion is proved directly instead.

Still required: actual stable-model and étale node-chart constructions; matching geometric versus arithmetic node counts and residue-field splitting; integral Petri direct-image identification; bounded stable metric corrections at 2 and 3; actual conductor/field-discriminant normalization; and the global adelic metric/height inequality. A raw plane discriminant is never assigned stable meaning by definition.

## Verification

`scripts/check_genus3_iteration31.py` builds the exhaustive six-module audit. The gate freezes the recursive RequestProject source closure, archived inputs, Lake configuration and compiler/runtime hashes. It scans for forbidden proof escapes and recursively permits only `propext`, `Classical.choice` and `Quot.sound`. Detailed results appear in the focused-check log and verification receipt; this is focused validation rather than a full-repository build.

Verified result: six producer modules, 83 declarations, 3,109 Lake jobs. The eight-file recursive RequestProject closure contained no forbidden proof tokens. Recursive axiom dependencies were exactly the standard three allowed axioms, and all frozen source/toolchain inputs remained unchanged. The supplementary symbolic output is archived as `GENUS3_ITERATION31_2026-10-09.symbolic-check.txt` and is independent of the Lean proof gate.
