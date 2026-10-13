# Faltings iteration 8 — original finite-flat degree-two morphism (source-only)

**Date:** 2026-10-12 (America/New_York). **Repository:** ChangweiZhou/arithmetic-cohomology. **Existing branch:** codex/faltings-branch.
**Starting head:** 1e2080a9926245039ee9731a49d37ffac2df0b1a.
**Execution:** No Lean/Lake compilation, no GitHub Actions, no new branch. All new formalization is **U — uncompiled source candidate**. A source declaration is not a Lean kernel-certified theorem.

## Critical-path target

The previous iteration had constructed, for the genuine ordered base B=X_C×X_C and true double subscheme D=V(I1 I2) in T=X_C×B, the actual evaluation-line splitting

\[
  d_*\mathcal O_D\cong s_2^*I_1\oplus\mathcal O_B
\]

with s2^*I1 a genuine locally invertible line on B. It had NOT yet shown the actual scheme map d:D→B is flat or finite locally free of degree two. Topological fibre cardinality is insufficient at the nonreduced diagonal.

The present iteration supplies the exact bridge to the original finite affine coordinate algebra and a target-local flatness proof from this real module action, without replacing D by a synthetic quadratic polynomial quotient.

## Three new concrete Lean source modules

### 1. ComplexFibreOriginalOrderedUniversalAffineSectionRankTwo.lean

Construct the actual categorical evaluation isomorphism of the real sheaf biproduct on every open U:

\[
 \Gamma(F\boxplus G,U)
  \simeq_{\Gamma(B,U)}
  \Gamma(F,U)\times\Gamma(G,U).
\]

It is induced by the pinned SheafOfModules.evaluation functor preserving binary biproducts and the pinned ModuleCat.biprodIsoProd, NOT by incorrectly treating arbitrary sheaf coproducts as sectionwise direct sums.

Apply the genuine original d_*O_D≅(s2^*I1)⊞O_B to produce on every REAL original parameter open U the actual linear equivalence

\[
 \Gamma(D,d^{-1}U)
  \simeq_{\Gamma(B,U)}
  \Gamma(s_2^*I_1,U)\times\Gamma(B,U).
\]

For ANY U inside a real open W with an actual s2^*I1 frame, the previously proved lineCoordinatesOfRestrictionIso yields

\[
 \Gamma(D,d^{-1}U)\simeq_{\Gamma(B,U)}
  \Gamma(B,U)\times\Gamma(B,U).
\]

The module structure on the left is the original ring map d.app U, rather than an artificially supplied action. This remains true at the collision diagonal.

### 2. ComplexFibreOriginalOrderedUniversalFiniteAffineFlatCriterion.lean

Derive a generic theorem for genuine finite morphisms f:D→B. Given an ACTUAL affine neighborhood U of each b∈B such that the ORIGINAL f.app U-algebra Γ(D,f^-1 U) has a TRUE R-linear equivalence to R×R, use pinned:

- RingHom.Flat definition and Module.Flat.of_linearEquiv for the actual map f.app U;
- finiteness ⇒ affine morphism, so the preimage of an affine U is actually affine;
- HasRingHomProperty.iff_of_isAffine for flatness of f restricted to U;
- IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict to deduce the scheme property Flat f from this real affine neighborhood family.

The genuine source algebra module has local rank two; no assertion that its multiplication is the product-ring multiplication is used.

### 3. ComplexFibreOriginalOrderedUniversalFiniteFlatDegreeTwo.lean

Specialize the genuine finite-map criterion to the ORIGINAL ordered universal double d:D→B. At any b∈B, use the independently proved LocallyRankOne(s2^*I1) to choose a line-frame neighborhood W of b, then choose an ACTUAL affine refinement U⊆W via exists_isAffineOpen_mem_and_subset. The actual affine structure-algebra rank-two equivalence follows from (1), respecting the original d.app U action. Apply (2) and the prior actual source finiteness theorem.

The module supplies named source declarations for:

- genuine original affine rank-two coordinate-algebra neighborhoods around ALL B-points;
- Flat d of the actual original scheme morphism;
- IsFinite d ∧ Flat d;
- an explicit degree-two statement combining actual finite-flatness with the original rank-two affine algebra module at every b.

No assumption of distinct tautological points. The diagonal is treated via the scheme-theoretic ideal PRODUCT I1I2 and its nonreduced quotient.

## Updated remaining-gap register (iteration 8)

| ID | Original mathematical producer | Source-level result |
|---|---|---|
| M2a-1 | Genuine original Cartier tensor cocycle | **U source-closed**, previous iteration |
| M2a-2 | True inclusion of product ideal in second-insertion kernel; both orders | **U source-closed**, previous iteration |
| M2a-3 / M2b | True supported incidence line and base evaluation kernel | **U source-closed**, previous iteration |
| M3a | Actual d_*O_D sheaf locally rank two on B | **U source-closed**, previous iteration |
| **M3b** | **Actual original finite morphism d is flat with affine-module rank exactly TWO** | **U source-closed in THIS iteration**; NO Lean elaboration |
| **M4a** | **Original involutive factor swap descends from B,T to D=V(I1I2) as a scheme morphism and preserves d** | **OPEN — first next map**; ordered B,T swap exists; prove product ideal invariant under that original automorphism, then descend |
| M4b | Sym² quotient/descent, actual degree-two universal unordered family | OPEN; requires genuine D swap and quotient |
| M4c | Original two-degree H0/H1 determinant insertion, connecting morphisms and signs | OPEN; requires swap compatibility and determinant comparison |
| A2/A3 | Global normalized Green O(p), canonical/Bergman area and theta metrics | OPEN; requires smooth geometric metrics and global gluing |
| A5/B | Vertical RR, adjunction, infinity/principal normalizations, Mumford/Noether/Quillen, divisor-zeta global geometry | OPEN; separate original geometric work |
| Faltings 2021 | Real semistable plumbing, period/Green-to-graph and delta asymptotics | OPEN; analytic geometric inputs |

## Source-only acceptance and known uncertainty

Three new source modules (11 new declarations) were checked statically for existence of all direct RequestProject imports, absence of literal declaration-level sorry/admit/axiom, balanced raw delimiters, and absence of new import cycles. All three are committed to the EXISTING codex/faltings-branch.

**No Lean compilation, Lake build, CI, theorem elaboration, print axioms or kernel certification.** Therefore the source-level labels above do not certify that the declarations elaborate or are theorem-proving artifacts accepted by Lean. In particular, the actual relative flatness and degree-two assertions are SOURCE CANDIDATES, not formal verification receipts.

**Next actual bisection edge M4a:** The existing ComplexFibreOriginalOrderedUniversalDoubleSwap.lean proves the TRUE involutive ordered-pair swap on B and T and its action on original tautological sections. Prove the actual ideal sheaf product I1I2 is fixed by pullback along this original involution, construct the induced actual D-scheme swap, verify d-equivariance and involutivity, then use that map for symmetric-square descent. Do not claim unordered descent from a merely abstract tensor symmetry.
