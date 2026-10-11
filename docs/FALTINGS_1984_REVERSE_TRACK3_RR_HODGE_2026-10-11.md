# Faltings 1984 — third reverse track, RR → Hodge index

**Branch:** `codex/faltings-branch` (do not create a parallel branch or merge into main yet).
**Source:** G. Faltings, *Calculus on arithmetic surfaces*, Ann. of Math. **119** (1984), §4 pp. 404–407 and §5 pp. 407–410. Original Theorem 4(c) and its proof are on pp. 408–409.
**Lean implementation:** `RequestProject/Faltings/RRToHodgeReverse.lean` (a WIP, not yet checked by the pinned Lean compiler).

## 1. Target, and exact reverse argument

Theorem 3 (printed p.405) for the original integral/arithmetic Euler characteristic and metrized intersection is

\[
\chi(L)=\tfrac12\langle L,L-\omega_X\rangle+\chi(\mathcal O_X).
\]

**Assume this theorem provisionally, without pretending that numerical `rrQuadratic` is the original geometric theorem.**

For an Arakelov divisor \(D\) perpendicular to the vertical component spaces \(V_v\), choose a divisor \(E\) of generic degree \(g-1\). Faltings removes the unwanted components of the relative \(\operatorname{Pic}^{g-1}\) to obtain a finite-type open \(P\) containing the points represented by \(E+nD\) for every integer \(n\). His metrized determinant–theta comparison on \(P\) is

\[
\lambda(Rp_*\mathcal L)\simeq\mathcal O_P(-\Theta).
\]

Along the sections \(E+nD\), the arithmetic RR quadratic law yields

\[
\chi(E+nD)
=\frac{n^2}{2}\langle D,D\rangle
+n\left(\langle E,D\rangle-\frac12\langle D,\omega_X\rangle\right)
+\chi(E).
\]

The determinant–theta *metric* identification gives an exact relation of degrees
\[
\chi(E+nD)=C-[K:\mathbf Q]\,h_\Theta(E+nD)
\]
for the appropriately normalized theta height and fixed constant \(C\) (some normalizations absorb \(C\) into the height). The canonical Néron–Tate quadratic height on \(J(K)\), together with the usual bounded difference from a theta Weil height, yields the genuinely quantitative growth statement

\[
\left|h_\Theta(E+nD)-n^2\widehat h(D)\right|\le C_1(n+1)
\quad (n\ge0).
\]

Comparing quadratic coefficients gives the *exact original sign and factor*

\[
\boxed{\langle D,D\rangle=-2[K:\mathbf Q]\widehat h(D)\le0.}
\]

The equality case requires the actual positive definiteness of the Néron–Tate height modulo torsion and the real/arithmetic vertical-fibre relation. RR alone cannot supply those inputs.

### What the new Lean declarations actually do

- `rrQuadratic_translate_nsmul`: derives the exact \(n^2\) expansion from `RRVariation.lean`'s symmetric biadditive intersection, rather than assuming the desired expansion.
- `quadraticCoeff_zero_of_linear_abs_bound`: proves that a real quadratic polynomial with \(O(n)\) absolute growth on all \(n\in\mathbf N\) has zero quadratic coefficient, using Archimedean unboundedness and elementary inequalities.
- `hodge_height_identity_of_rr_theta`: takes three **independent** source inputs — original RR, theta-determinant metric degree equality, and \(O(n)\) theta-height asymptotics — and deduces the exact \(-2[K:\mathbf Q]\) formula. There is no Hodge sign premise.
- `hodge_index_nonpos_of_rr_theta`: adds **nonnegative** Néron–Tate height and derives nonpositive intersection square.
- `hodge_index_nonpos_of_vertical_orthogonal_decomposition`: combines the preceding result with a vertical nonpositive component, assuming actual orthogonality and a decomposition of the degree-zero divisor. The decomposition is explicitly OPEN.

None of these source-level lemmas means that the original `ArakelovDivisor` object has been connected to `AdditiveIntersection`. A `sorry`-free text file that has not been typechecked is **not** a kernel proof.

## 2. Scope restrictions that cannot be erased

| Gate | What must be constructed | Status |
|---|---|---|
| H0: source RR | True \(\chi(H^0)-\chi(H^1)\), actual metric and original arithmetic intersection | **Assumed** for reverse proof only |
| H1: vertical fibre form | Original geometric component matrix and orthogonal decomposition | Numerical arbitrary-multiplicity theorem **exists** in `Calculus/WeightedFibreHodge`; original geometry not yet attached |
| H2: Picard finite-type slice | Actual \(\operatorname{Pic}^{g-1}\), open \(P\), section \(E+nD\), determinant/theta comparison | **Open** |
| H3: metric theta height | Pullback degree of \(\mathcal O_P(-\Theta)\) equals actual determinant-Euler degree with correct normalization | **Open** |
| H4: height quadratic growth | \(h_\Theta(E+nD)=n^2\widehat h(D)+O(n)\), positive definite quadratic height on \(J(K)\) mod torsion | **Open** |
| H5: complete global Hodge | Every degree-zero class orthogonally splits into vertical plus Jacobian representatives, with all finite/infinite places | **Open** |
| H6: Lean proof acceptance | Focused `lake env lean`, then kernel/axiom audit on named endpoints | **Not run** |

**Important independence:** The p.409 height comparison is not a theorem of abstract bilinear algebra and does not follow from the RR identity by itself. H2/H3/H4 are substantive geometric/arithmetic results. Proving the sign by assuming \((D,D)\le0\) is forbidden and has not been done here.

## 3. Backward continuation toward *unconditional* Faltings RR

The existing `RequestProject/Faltings/NoetherToRRReverse.lean` already proves a conditional three-step divisor induction. **Do not duplicate** it. A genuine discharge of its hypotheses must give:

1. **Theorem 1(iii), metrized point insertion** (pp. 395–397): the original exact sequence at a horizontal section induces an *isometry* on the metrized determinant \(\lambda(R\Gamma)\), including the Green point-fibre and residue metric. The existing `DRR/Divisor/CurveInsertionMaps.lean` constructs the algebraic determinant morphism but not the metric isometry; the analytic `ComplexFibreIntegratedDeterminantMetrizedLine` is not yet shown to match it. This is the current hard front gate.
2. **Vertical insertion**: actual sheaf/cohomological Euler change for a fibre component, using finite-curve Riemann–Roch and true arithmetic adjunction with the original intersection pairing.
3. **Infinite-fibre insertion**: original scalar metric scaling and normalization, not an arbitrary numeric real fibre operation.
4. **Divisor presentation**: finite extension, Cartier/Weil identification, genuine principal-divisor invariance and reduction to the three allowed steps, not an assumed spanning axiom.
5. **Original RR endpoint**: identify the actual arithmetic \(\chi\) with the right-hand side of Theorem 3; reuse existing `rr_of_three_local_insertion_rules_global`.

The corresponding `RRVariation` / `NoetherToRRReverse` are algebraic scaffolding already on the branch. The primary source p.405 requires the original determinant insertion metric, not a restatement of an arbitrary property of \(\chi\). The earliest useful next proof is the original arithmetic determinant insertion/base-change commuting square, followed by the actual analytic metric bridge; do not start another generic RR interface file.

### Result at the end of this iteration

- Conditional numerical height identity and sign: **formal source committed, unverified**.
- Conditional orthogonal-splitting Hodge inequality: **formal source committed, unverified**.
- Full original geometric Hodge index: **not claimed**.
- Unconditional Faltings arithmetic RR: **not claimed**, because Theorem 1(iii) and genuine local insertion producers are still missing.
- No merges and no edits to the accepted `RequestProject/Faltings.lean` umbrella import.

### Required narrow verification

Using repository's pinned toolchain and cached mathlib:
```bash
timeout 280s lake env lean RequestProject/Faltings/RRToHodgeReverse.lean
```
Only after this succeeds, create a minimal checker importing that module and issue:
```lean
#print axioms ArithCoh.Faltings.hodge_height_identity_of_rr_theta
#print axioms ArithCoh.Faltings.hodge_index_nonpos_of_rr_theta
#print axioms ArithCoh.Faltings.hodge_index_nonpos_of_vertical_orthogonal_decomposition
```
The current execution environment has no `lean`/`lake` binary and cannot resolve external Lean downloads, while the repository's GitHub Actions budget has been reported exhausted. Thus this work is **not compiler-verified**. Do not run the full several-thousand-module root build just to test these declarations.
