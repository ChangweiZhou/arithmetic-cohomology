# Faltings 1984 reverse sweep: actual K-units and fixed-class Green/Epstein (p.420–421)

**Date:** 2026-10-11. **Working branch:** `codex/faltings-branch` only. No merge, no full build or Actions. **Verification:** Lean sources committed, NOT compiled or kernel-checked.

## Why this is the critical predecessor of Z13

The global Z13 Tannery proof needs an upper bound on each fixed divisor-class series. The uniform Gaussian proof now has genuine abstract Haar ball packing and dyadic section partitions, but its `hClassByShells` and `hEpstein` inputs could not be supplied merely by counting all sections: Faltings, p.420–421, parametrizes the ORIGINAL effective finite Arakelov divisors of a fixed class by nonzero integral sections **modulo K-units**, with a prescribed infinite-fibre metric correction and modulo perpendicular (-2) components.

One may NOT count every unit multiple as a different divisor, assume an arbitrary balancing array, or assume `hNormUpper` outright. This wave replaces those defects with actual number-field and O_K-module producers.

## 1. True weighted product-formula invariance

`DivisorZetaWeightedUnitBalance.lean` defines

`mass(a) = Σ_(w|∞) mult(w)·a(w)`,

using Mathlib's actual `InfinitePlace K` and multiplicities 1 or 2. It invokes the pinned

`NumberField.Units.sum_mult_mul_log`,

to derive **for every unit u ∈ (O_K)^×**

`mass(a + log|u|) = mass(a)`.

Consequently a genuine local norm scaling law for sections,

`localLog(u•f,w)=localLog(f,w)+log|u|_w`,

produces invariance of the arithmetic class logarithmic height. `DivisorZetaActualUnitEpstein.arithmetic_fixed_class_log_height_well_defined` then shows that this log-height is independent of the chosen orbit representative. This does **not** postulate unit-invariant weights as a quotient axiom.

## 2. Restore the distinguished infinite place omitted by Mathlib's logSpace

The earlier `DivisorZetaDirichletUnitRadius.lean` already uses the REAL `unitLattice K` image of `(O_K)^×`, and rounds a point in Mathlib's `logSpace K`. That log space deletes a distinguished place w₀. For Faltings' original scalar norm comparison the missing place CANNOT be ignored.

The new `numberField_exists_weighted_all_place_balancing_unit` starts from ANY real local-log vector a(w), defines

```
k = [K:Q] = Σ_w mult(w),
mean(a) = (Σ_w mult(w)*a(w))/k,
b(w) = mult(w)*(a(w)-mean(a)),      Σ_w b(w)=0,
x(w) = -b(w)  on all w≠w₀.
```

Dirichlet's real lattice covering yields a true integral unit u with

`||x-logEmbedding(u)||∞ ≤ R_K`.

For w≠w₀ this directly gives `mult(w)(a(w)-mean(a)+log|u|_w) ≤R_K`. For w=w₀ the weighted zero-sum identity and original product formula recover its coordinate, bounded by the sum of at most #places previous errors. Since `mult(w)≥1`, we derive simultaneously for EVERY real/complex place

```
a(w)+log|u|_w ≤ mean(a) + (#InfinitePlaces(K)+1)*R_K.
```

The precise constant is unimportant for abscissas but importantly is *independent of the divisor class and section*. No `hUnitBalanced` premise remains in this new producer.

## 3. Construct the ACTUAL O_K-unit orbit quotient of nonzero sections

`DivisorZetaUnitOrbitSectionSeries.lean` constructs the scalar action of genuine `(O_K)^×` on the subtype of nonzero sections of an `O_K`-module M, proves that unit multiplication cannot send a nonzero section to zero, and uses Mathlib's `MulAction.orbitRel.Quotient` (not a custom equivalence relation).

`Quotient.out` selects one representative per orbit and is INJECTIVE. `Summable.tsum_le_tsum_of_inj` proves, without assuming an orbit-series bound:

```
Σ_(orbit q) w(rep(q)) ≤ Σ_(f ≠0) w(f)
```

for nonnegative summable weights. The exp-weight version is also a named result.

**Still geometric:** instantiate M as the genuine integral global section lattice `Γ(X,O(D₀+E))`, and prove equality of original normalized effective Arakelov divisors iff their meromorphic section representatives differ by an integral K-unit, including exceptional (-2) vertical pieces. The O_K-action alone does not supply this equivalence.

## 4. Choose exactly one BALANCED representative per unit orbit

`DivisorZetaBalancedUnitOrbits.lean` combines the previous two results. Its constructed `arithBalancedUnitOrbitRep` is obtained by acting on `Quotient.out(q)` with the actual balancing integral unit. It proves:

* The balanced representative projects back to the SAME quotient orbit (no class change).
* Balanced selection is injective; no orbit can be double-counted.
* Under the true local metric covariance equation, every local L² logarithm of the representative is bounded by the original weighted mean plus the field-only constant.
* The arithmetic logarithmic mean is unchanged by balancing, using the actual product formula.
* Any nonnegative summable lattice series bounds its balanced-orbit subseries, with the inequality DERIVED rather than asserted.

There is no K-unit balance axiom or fictional positive-divisor counting map.

## 5. Compose the genuine unit theorem with Green → Epstein

`DivisorZetaActualUnitEpstein.lean` defines the actual weighted square of archimedean L² norms from local logarithms,

```
S(f) = Σ_w mult(w) exp(2 logL2(f,w)) > 0.
```

The input is now only the true local Green estimate (from p.393, 420–421)

`logL2(f,w) ≤ logGreenMean(f,w)+d*B`

and the local metric scalar law under actual integral units. The theorem
`arithmeticBalancedOrbit_L2sq_upper_of_Green` DERIVES

```
S(f_bal) ≤ k exp(2*( λ(f)/k + d*B + C_K )),
 λ(f)=Σ_w mult(w) logGreenMean(f,w), k=[K:Q].
```

It invokes the ALREADY EXISTING `archimedeanL2_units_balanced_upper` with the now constructed all-place balancing unit. The theorem
`arithmeticUnitOrbit_Epstein_term_of_Green` then invokes the existing arithmetic `GreenEpsteinComparison` to produce, with `s,r≥0`,

```
exp(-s*r*λ(f)) ≤ exp(s*r*k*(dB+C_K)) *
       (S(f_bal)/k)^(-s*r*k/2).
```

There is NO `hNormUpper` premise in that final endpoint. The source's exact -s*r*k/2 exponent and real/complex place weights are retained. The original curve Green factorization, normalization and section-space Hilbert norm remain to be instantiated (geometric, not numerical).

## 6. Present status and remaining reverse gates

| Register | What this wave changes | What's still missing |
|---|---|---|
| Z04, p.420 | Genuine unit action, quotient, one representative per orbit, actual weighted balancing, orbit-series injection | Original H⁰ sections, principal divisor/finite-infinite correction, exceptional (-2) quotient |
| Z05, pp.420–421 | Weighted arch logarithmic mass/product-formula invariance and L² Green/Epstein comparison | Original intersection pairing and norm/Green comparison |
| Z06, p.421 | Orbit-summability comparison reduces this part to existing real-lattice inverse-power convergence | Original arithmetic integral lattice, unit-orbit-to-divisor identification |
| Z07, p.421 | NO new pole assertion; remains OPEN | Genuine fixed-class meromorphic continuation and strictly positive residue; Mathlib norm-power summability is insufficient |
| Z10–Z13, pp.421–422 | Makes prior `hEpstein` and `hClassByShells` predecessor gates concrete | Exact dyadic partition after choosing unit reps, uniform geometry, class sum and fixed-class pole |

**Urgent mathematical subtlety:** A section may have vertical (-2)-curve components. The original nonzero-section Hodge/Jensen lower bound used for separation must be justified after eliminating these components, including finite base extension; it cannot automatically be assumed for every linear difference f−g merely because it holds for a chosen positive divisor.

**Compiler status:** source-level only. New named declarations contain no intentionally added `sorry`/custom `axiom`, but that is NOT a kernel acceptance test. Audit: `RequestProject/Verification/FaltingsZ04UnitOrbitAudit.lean`. The original `RequestProject/Faltings.lean` umbrella import has not been changed. No CI or GitHub Actions run was triggered. No merge to main.

**Next reverse producer:** use the genuine original `Γ(X,O(D₀+E))` integral section module from existing DRR global-cohomology infrastructure; prove its O_K-unit action and Cartier principal divisor class-preservation on the actual semistable surface; then identify fixed-class orbits with source effective divisors. This is more useful than adding a new generic `hOrbitCount` assumption. In parallel investigate the genuine Epstein lattice zeta simple-pole producer for Z07, which is NOT available from the right-half-plane lattice convergence lemma alone.

## Additional Z06/Z07 source-faithfulness: COMPLEX parameter and positive pole

`DivisorZetaFixedClassFromUnitOrbits.lean` now assumes
covariance of BOTH the original local L² metric and the Green
logarithmic means under actual integral units, and derives that
the quotient height is well-defined. It proves REAL `s>h0/r`
series convergence with the existing Green/Epstein-to-discrete
lattice majorant.

`DivisorZetaComplexHalfPlaneFromUnitOrbits.lean` transports
this to the source's COMPLEX half-plane using the exact norm

```
‖exp(-s·r·λ)‖_ℂ = exp(-(Re(s)·r)·λ).
```

It proves absolute summability of the genuine unit-orbit
Dirichlet weights for `Re(s)>h0/r` under the displayed original
metric/geometric inputs, **not** meromorphic continuation.

For Z07, Mathlib's pinned
`tendsto_sub_mul_tsum_nat_rpow` proves the 1-dimensional
Riemann zeta right-hand residue. The new
`DivisorZetaRankOnePoleTest.lean` derives the rescaled rank-one
norm-lattice pole

```
lim_{s↓1/r} (s-1/r) Σ_{n≥1} n^(-s r) = 1/r > 0.
```

It is a model of the rank-one quotient over Q, not an
identification with Faltings's original arithmetic divisor
series. In particular, neither this test nor an upper Epstein
bound determines the pole of a general Green-weighted class
series: an arbitrary exponentially thinned positive subseries
may lie under an Epstein majorant yet have no pole.

The genuinely missing analytic Z07 critical path is:

1. Construct the actual unit-orbit theta kernel and geometry-of-numbers
   normalization for a full projective module (arithmetic section lattice)
   over O_K, with the original real/complex L² metrics.
2. Prove Poisson transformation / Mellin continuation with exact
   covolume factor (and torsion-unit quotient), not merely a
   convergence comparison.
3. Control Faltings's original Green-based height against that
   kernel sufficiently precisely to transfer the residue; a
   one-sided inequality does not suffice.
4. Establish a strictly positive residue for each relevant
   effective class using the genuine nonzero section lattice
   and its covolume. Then invoke Z13's uniform class envelope.

Current focused source audit is
`RequestProject/Verification/FaltingsZ04UnitOrbitAudit.lean`.
None of the new Lean sources has been kernel-checked here.
