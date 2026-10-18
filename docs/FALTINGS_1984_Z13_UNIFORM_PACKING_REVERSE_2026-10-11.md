# Faltings 1984 reverse sweep — Theorem 8 Z13 (pp.421–422), uniform class residue bound

**Working branch:** `codex/faltings-branch`. **Status:** mathematical analytic implication assembled as new Lean sources, but not compiled/accepted. No merge or root umbrella imports. Prior register: `FALTINGS_1984_POST_RR_ALL_ASSERTIONS_2026-10-11.md`.

## The missing step and why the previous shortcut fails

The previously established `divisorZeta_global_positive_residue_of_classwise` uses Tannery and asks for a summable upper envelope `hUniform` for the *entire* normalized class series: `|(s-σ) ζ_E(s)| ≤ g(E)`. The p.422 bound

```
λ_E(f) ≥ a ||E||² - b    (a>0)
```

alone only bounds the minimum log height of the effective section in each class. Summing the scalar bound over infinitely many nonzero sections gives an infinite bound and is invalid. We must combine the height lower bound with *finite-dimensional packing of the integral section lattice*, retaining the correctly weighted class-independent Green and Dirichlet-unit constants.

## Actual mechanism (no global uniformity premise)

Fix generic divisor degree `d`, number-field degree `k=[K:Q]`, polarization degree `r>0`, and let `N` be the MAXIMUM **real lattice rank** of the section spaces in all relevant classes, so `σ=N/(r*k)` (if the geometric generic section dimension is `n`, then `N=n*k`). Write `s=σ+t`, `t>0`, and `q=s*r*k=N+(r*k)t`.

For each degree-zero divisor class E and each **nonzero integral section f**, the original p.422 effective-divisor inequality + §5 Hodge coercivity + affine-square completion give

```
λ_E(f) >= α ||E||² - β.
```

Jensen with the original real/complex weights says `λ_E(f) <= k log ||f||`, where `||f||` is the appropriately normalized global real L² norm (e.g. `sqrt(S/k)` for `S=Σ ε_v ||f||²_{L²,v}`). Therefore

```
||f|| >= m_E := exp((α||E||²-β)/k) > 0.
```

This is not merely a lower bound for the selected unit representatives. **Apply it to the difference f−g of any distinct integral sections in the SAME class.** This difference is itself a nonzero integral section, hence `||f−g||>=m_E`. A selected set of K-unit-balanced representatives is a subset of this separated lattice; choosing at most one representative per unit orbit avoids duplication.

### Rank-N packing lemma (next independent formal geometric producer)

Let S be a finite subset of an N-dimensional real normed vector space such that every two distinct points are at distance at least `m>0`, and assume `||x||<R` for all x∈S. Open radius-`m/2` balls around its points are disjoint and contained in the radius-`R+m/2` ball around 0. Translation-invariant Lebesgue/Haar measure with `vol(B(0,u))=u^N vol(B(0,1))` gives

```
  #S (m/2)^N vol(B(0,1))
   <= (R+m/2)^N vol(B(0,1)),
  #S <= (1+2R/m)^N.
```

This is uniform in the *shape*, *covolume* and *class E* of the lattice. For the dyadic shell

```
S_{E,j} = { nonzero (selected) sections : m_E*2^j <= ||f|| < m_E*2^(j+1) },
```

we get `#S_{E,j} <= (1+2^(j+2))^N <= 5^N * 2^(j N)`. The argument is valid with `N` an upper bound for rank because the smaller-dimensional span can be used for its volume. The corresponding Lean proof can use pinned `Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean` (`Measure.addHaar_ball_of_pos`) and `Mathlib/MeasureTheory/Measure/Basic.lean` (`measure_biUnion_finset`). **This volume-packing lemma is NOT yet kernel formalized.** An abstract assertion that the entire class series has a uniform majorant is not a substitute.

### Dyadic shell and geometric series

The previously established pointwise Green/divisor-product plus Dirichlet-unit comparison gives (with class-independent B)

```
exp(-s*r*λ_E(f)) <= B ||f||^(-q).
```

The packing count and minimal norm yield

```
∑_{f∈S_{E,j}} exp(-s*r*λ_E(f))
 <= 5^N*B * exp[-q(α'||E||²-β')] *
      exp[-j(q-N)log 2].
```

Here `α'=α/k>0`, `β'=β/k`. It is crucial that `q=N+(r*k)t`, so `q-N=(r*k)t`, *not zero* when `s>σ`.

Summing the nonnegative geometric series gives an **actual summable** fixed-class shell series and

```
t ζ_E(σ+t)
 <= 5^N B exp[-(N+(r*k)t)(α'||E||²-β')]
    * t/(1-exp(-(r*k)t log2)).
```

The EXISTING `DivisorZetaDyadicPoleFactor.dyadicPoleFactor_le_two` shows `u/(1-exp(-u))<=2` for `u=(r*k)t log2 ∈(0,1]`. If `0<t<=δ`, with `(r*k)δ log2<=1`, then

```
0 <= t ζ_E(σ+t)
 <= C * exp(-N α' ||E||²),
C = [2 * 5^N * B / ((r*k) log2)] *
    exp[(N+(r*k)δ) β'].
```

**C is class- and s-independent.** This was the missing mathematical uniformity statement, now derived from local packing and termwise estimates.

### Summing the classes and residues

The arithmetic degree-zero classes modulo fibres/principal/exceptional components have a finite-rank Mordell–Weil lattice plus finite torsion/cosets (still to attach to genuine geometry). In an actual discrete `ZLattice L` of real rank `h`, for `a>0` the Gaussian is summable:

```
∑_{E∈L} exp(-a||E||²) < ∞.
```

A nontrivial **new source-level Lean producer** derives this from Mathlib's pinned `ZLattice.summable_norm_rpow`: for `n=h+1`,

```
exp(-a*x²) <= (n/a)^n / x^(2n),  x>0,
```

so the nonzero-lattice Gaussian is dominated by a summable inverse power `2n>h`. The zero vector contributes just one term. A separate theorem packages `C exp(-Nα'||E||²)` as a summable envelope. Finite torsion and finite-index **translated cosets** require a separate geometric group/class identification. Their analytic Gaussian summability is now derived in `DivisorZetaFiniteIndexCosetGaussian.lean` from `‖z‖²≤2‖z−x‖²+2‖x‖²` and the unshifted lattice Gaussian, including a finite sigma-family of cosets.

The new composite `global_positive_divisor_pole_of_uniform_section_packing` constructs the above envelope and even derives the *residue* bound by taking the limit. It then invokes the existing Tannery endpoint. Unlike its predecessor, there is **no `hUniform` or `hResidueLe` hypothesis**. It still assumes actual fixed-class right-hand limits with at least one strictly positive residue (Z07).

## Lean declarations (source-level WIP)

1. `DivisorZetaUniformSectionPacking.lean`
   - `class_minimum_L2_norm_of_gaussian_height`: Jensen gives shortest-vector lower norm.
   - `class_dyadic_shell_bound_of_count_and_norm`: derive the exact finite shell mass from counting, logs, per-term Epstein.
   - `class_series_uniform_gaussian_of_shell_bounds`: full normalized geometric-series bound, shell Summable conclusion, uniform explicit Gaussian coefficient.
2. `DivisorZetaJensenLatticeSeparation.lean`
   - `arithmetic_section_lattice_pairwise_separated`: use preceding Jensen result on f−g, **without assuming pairwise separation**.
3. `DivisorZetaClassGaussianSummable.lean`
   - `gaussian_le_inverse_even_power`: elementary exp/power comparison for all x>0.
   - `class_gaussian_summable_on_discrete_ZLattice`: derive summability from pinned Mathlib power-series theorem; special treatment of zero vector.
   - `class_gaussian_envelope_summable`: source-specific class Gaussian weighted envelope.
4. `DivisorZetaGlobalPoleFromPacking.lean`
   - `global_positive_divisor_pole_of_uniform_section_packing`: classwise fixed limits + actual shell/Jensen/Epstein/packing inputs + class Gaussian => global strictly positive right-hand residue. Constructs `hUniform` and residue domination.

Focused `#print axioms` entries: `RequestProject/Verification/FaltingsZ13UniformPackingAudit.lean`. These are NOT typechecked: `lake`/`lean` are absent locally, no GitHub Actions requested.

## Precisely remaining gates, in reverse order

- **Z13 packing**: the finite-dimensional Haar-volume argument and uniform `5^N` bound are now written as conditional Lean proofs in `DivisorZetaHaarBallPacking` and `DivisorZetaGeometricShellCount` (NOT typechecked). Remaining: instantiate the original algebraic (H^0) sections with the correct global real (L^2) norm and Haar space; connect to unit-orbit representatives.
- **Z13 section correspondence**: the unique dyadic index and nonnegative infinite tsum partition of ALL nonzero integral sections are now constructed in `DivisorZetaDyadicSectionPartition.lean` (unverified source). Still missing: **one selected K-unit-balanced representative per original effective divisor class modulo (−2) components**, the transfer of the partition through that quotient, finiteness of each original shell, and source Green/Epstein norm comparison with real/complex place multiplicities.
- **Z13 class geometry / Z09**: identify quotient by fibres/principal/exceptional parts with a finite union of lattice translates and attach the coercive Mordell–Weil norm. The finite-coset Gaussian SUMMABILITY is now proved conditionally at the lattice level; only the actual arithmetic group/representative/weight identification remains.
- **Z07**: produce the actual fixed-class simple pole/positive residue at `s=n/r` rather than assuming it. This requires a normed section lattice, units and the exact meromorphic pole with source normalization.
- **Z12, Z11, Z10**: original p.422 finite/infinite intersection, effective divisor decomposition after field extension, and Hodge/adjunction; existing abstract/formal algebra is not sufficient without the original semistable model.

The next backwards move after the PACKING producer is Z12→Z10; do not start another generic 'uniform series' axiom. This document is a specific mathematical handoff, not a certificate that original Theorem 8 is proved.

## Later reverse-wave delta: genuine Haar packing and section partition

The original ball-packing hypothesis `hShellCount` is **no longer
mathematically primitive** for a finite subset of a real normed
integral section lattice:

- `DivisorZetaHaarBallPacking.lean` proves
  `#S·(m/2)^N≤(R+m/2)^N` using pairwise-disjoint balls and
  the pinned Mathlib `Measure.addHaar_ball_of_pos` theorem.
  Algebraically it yields `#S≤(1+2R/m)^N` and then
  `#S≤5^N·2^(jN)` for dyadic radius `R=m·2^(j+1)`.
  It includes a separate theorem for variable section dimension
  `N_c≤N`, not a false assertion that all classes have equal h⁰.
- `DivisorZetaGeometricShellCount.lean` takes the prior
  `arithmetic_section_lattice_pairwise_separated` theorem,
  obtains pairwise separation for the IMAGE of a Finset of
  actual Z-submodule sections in their ambient real vector space,
  derives positivity of unit-ball Haar mass from the Haar
  measure typeclass, and then applies the new packing theorem.
  Neither finite-shell counts nor pairwise separation are inputs.
- `DivisorZetaDyadicSectionPartition.lean` proves unique
  containment of any nonzero integral section with norm ≥m in
  a dyadic annulus. It constructs an equivalence between all such
  sections and the dependent sum of index fibres and applies
  ENNReal Tonelli to get exact infinite-series reindexing without
  a summability premise.

**Crucial firewall:** the final Z13 composite still takes
`hShellCount` and `hClassByShells` as explicit inputs because
the original effective arithmetic divisor set is not yet
identified with the unit-quotiented section lattice.
Those hypotheses are now supported by genuine source-level
packing/partition PRODUCERS on the integral lattice type,
not yet fully wired to original geometry. No theorem about
original effective divisors has been certified.
All new declarations are source WIP with [skip ci],
with zero accepted Lean typechecks or kernel audits here.

Focused audit in
`RequestProject/Verification/FaltingsZ13UniformPackingAudit.lean`
includes these new declarations. Do not substitute a new generic
`hUniform` axiom for the remaining unit quotient or fixed-class pole.
