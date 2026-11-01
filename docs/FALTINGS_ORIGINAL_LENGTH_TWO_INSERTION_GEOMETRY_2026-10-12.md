# Faltings 1984 — original length-two insertion geometry, source-only iteration

Date: 2026-10-12 (second source pass).  
Repository: `ChangweiZhou/arithmetic-cohomology`.  
Branch: **`codex/faltings-branch` (unchanged)**.  
Starting commit: `1de88d74a9841dac852238cc622c4777266efdf3`.  
Validation: **NO Lean compilation, Lake, GH Actions execution or new branch**.

## Scope and acceptance boundary

Ten Lean files were added, directly to the existing branch, with 12 commits including narrow static repairs. These are **U: unverified proof sources**, NOT kernel-accepted theorems. A static repository audit of the ten files found their direct `RequestProject.*` imports, balanced raw delimiters, and no `sorry`/`admit`/`axiom` declarations after stripping comments. **Static inspection cannot show successful elaboration, semantic correctness, absence of undeclared premises, or absence of downstream proof regressions.** The project has not been rebuilt.

This work targets Faltings Theorem 1(iii) original two-point insertion as a prerequisite for Theorem 3 arithmetic RR. It reuses both the earlier original global Green/`O(p)` point-fibre work and the existing geometric `DRR.InsertionMaps.SubmoduleFiltration.square`; it does not reconstruct generic determinant maps.

## Newly authored geometric proofs

1. `ComplexFibreOriginalFirstJetDeterminant.lean`: on the **original affine sheaf section ring**, derive first-jet multiplication by the original Kähler Leibniz law, determinant antisymmetry, weight-two covariance `det J_p(us,ut) = u(p)^2 det J_p(s,t)`, and the nonzero jet frame determinant `det J_p(1,t) = t'(p)` for an original Cartier generator.
2. `ComplexFibreOriginalTwoPointEvaluation.lean`: prove the **original restricted algebraic chart coordinate** evaluates as `x(z)=z+c`; use the actual section `x` to interpolate arbitrary pairs of complex values at different original points. This constructs a surjective genuine double evaluation map, proves the two original evaluation ideals are comaximal and identifies its kernel as their **ideal product**.
3. `ComplexFibreOriginalTwoPointQuotient.lean`: the resulting actual section-ring quotient by that kernel is `ℂ²`, with complex dimension two, for distinct points.
4. `ComplexFibreOriginalTwoPointJetDegeneration.lean`: original raw two-evaluation determinant `D(z,w)` factors *for all z,w* as `(w-z)N(z,w)`, with `N` built from actual analytic divided differences. It is analytic at collision and satisfies `N(z,z)=det J_z`; the ratio `D(z,w)/(w-z)` therefore has the exact original first-jet limit. Derive `D(us,ut;z,w)=u(z)u(w)D(s,t;z,w)` and the corresponding diagonal-compatible identity for `N`.
5. `ComplexFibreOriginalLengthTwoEvaluation.lean`: define one ℂ-linear normalized map `T(z,w): Γ(W,O)→ℂ²`, using the original two evaluations divided by coordinate separation off diagonal and the original Kähler derivative on the diagonal. Its kernel is **`m_z m_w` for all pairs**, including `m_z²` at collision, and its quotient is two-dimensional.
6. `ComplexFibreOriginalLengthTwoBasis.lean`: on the genuine principal chart, the original regular sections `1,x` satisfy `T(z,w)(1)=(1,0)` and `T(z,w)(x)=(x(z),1)`. Their determinant is identically **one** at all pairs. This gives an explicit generator-free interpolation formula and uniform surjectivity, without requiring a separately supplied Cartier equation for the surjectivity step.
7. `ComplexFibreOriginalLengthTwoInsertionFiltration.lean`: restrict the second normalized quotient coordinate to the **original point ideal** `m_z`, constructing an actual surjective `m_z→ℂ` whose kernel is exactly `m_zm_w`. Away from collision the map is `s↦s(w)/(w-z)`; at collision it is the original `m_z→ℂ` Kähler derivative. This realizes the first/second insertion local filtration, not a numeric dimension proxy.
8. `ComplexFibreOriginalLengthTwoExactFiltrationSquare.lean`: instantiate the existing **`DRR.InsertionMaps.SubmoduleFiltration.square`** on actual submodules `A=ker T(z,w)≤B_z=ker E_z≤Γ(W,O)`. This produces the four exact rows and their commuting module-map filtration square. Derive equality of the underlying length-two kernel for both orders from `m_zm_w=m_wm_z`.
9. `ComplexFibreOriginalLengthTwoSwapCoherence.lean`: derive the actual order-reversal matrix on normalized quotient coordinates as the **unipotent shear**
   ```text
   [ 1   w-z ]
   [ 0    1  ]
   ```
   with determinant exactly 1, including at collision. Therefore the original normalized two-point determinant is symmetric under adjacent swap. This is the correct local orientation normalization, not a global graded determinant-line map.
10. `Faltings/Calculus/Theorem1OriginalGreenJetResidue.lean`: compose the actual original Cartier first-jet determinant with the previously constructed global Green regularized metric:
   ```text
   H_t(p) * |det J_p(1,t)| = exp(-Re R_p(p))
                               = exp(originalGreenCanonicalResidueLog(p)).
   ```
   The derivative `t'(p)` cancels the denominator of `H_t(p)`; neither quantity is an arbitrary assigned residue scalar. The pole datum is produced from the original curve in the specialized theorem.

## Remaining ACTUAL predecessor of Faltings Theorem 1(iii)

The new square is a **degree-zero affine-original-section filtration**. To obtain the original geometric point insertion of Faltings pp.395–397, still prove:

* The global relative length-two closed subscheme (including collision) with the source-defined ideal, quotient sheaf, and finite-flat rank-two structure; transport the local `(1,x)` basis and normalized determinant transition across genuine chart overlaps.
* The original sheaf short exact sequence `0→L(-p-q)→L→L|_{p+q}→0` and its one-point subquotient sequences, with the correct *cohomological degree-one* model and connecting homomorphism.
* Actual two-degree filtration squares and their commuting comparison into the existing `DRR.Divisor.arithmeticInsertion` (with the original S6 integral H¹ and torsion, and relevant archimedean base change). Then apply the already constructed `canonicalInsertionMap_filtration`, retaining Koszul signs.
* The original Green point-fibre metric on the actual quotient determinant, with this iteration's diagonal residue normalization, and compatibility with the genuine arithmetic determinant metric, without assuming the target isometry.
* Theta/Abel–Jacobi determinant-line comparison, actual curvature equality, and metric descent from ordered divisors to original metrized line bundles. These remain necessary for Theorem 1 and RR.

For arithmetic RR Theorem 3, the vertical-component geometric insertion/finite-field adjunction, infinite-place metric increment and global divisor-generation/principal-relation invariance are still open. Noether Theorems 6–7 still require the original integral global Mumford section, cotangent/boundary gluing, archimedean delta/eta metric and arithmetic-degree comparison. Divisor-zeta Theorems 8–9 still require the original effective-divisor/unit-orbit correspondence, classwise fixed pole and geometry/height estimates, as well as actual covering/pushforward. **None of these endpoints is claimed completed by this iteration.**

## Recommended source-check order after explicit authorization

Check only the first-jet determinant and original two-point evaluation files first; then quotient/diagonal degeneration; then normalized length-two family, basis and second insertion; finally the submodule-filtration-square and swap coherence; separately check the Green-jet residue bridge. Preserve existing verified sources and split imports rather than triggering a broad graph rebuild. No such check was executed in this pass.
