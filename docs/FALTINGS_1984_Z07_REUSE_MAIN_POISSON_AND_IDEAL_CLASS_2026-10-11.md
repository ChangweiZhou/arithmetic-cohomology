# Faltings 1984 reverse sweep — reuse main Poisson, close ideal-class pole model

**Date:** 2026-10-11. **Branch:** \`codex/faltings-branch\`, no main merge or umbrella imports. **Verification:** pinned Mathlib/main sources inspected directly; new Lean modules committed as SOURCE WIP, uncompiled, with a focused audit.

## 1. User correction: do not redo Poisson summation

The main branch at \`bfffb76655dad92daef8c6facff1809e00f7b209\` ALREADY contains
\`RequestProject/Lattice/Poisson.lean\`. The identical path exists on the Faltings branch. Its theorem
\`ArithCoh.tsum_eq_tsum_fourier\` proves the full-rank Euclidean lattice Poisson identity

\[
  \sum_{\lambda\in\Lambda} f(x+\lambda)
   =\operatorname{covol}(\Lambda)^{-1}
      \sum_{\xi\in\Lambda^\#}
        \widehat f(\xi)e^{2\pi i\langle \xi,x\rangle}
\]

under explicit local-summability, integrability and dual-summability hypotheses. It is NOT merely a graph Poisson equation or a rank-one Gaussian formula. The theorem is a genuine full Euclidean lattice / torus Fourier-series result. It must be IMPORTED/REUSED as needed, never reproved in new Faltings analytic files.

Also, pinned Mathlib already has \`NumberField.mixedEmbedding.fundamentalCone.exists_unit_smul_mem\`, \`unit_smul_mem_iff_mem_torsion\`, \`idealSetEquivNorm\` and \`volume_normLeOne\`. These construct a fundamental cone for all number-field unit orbits modulo torsion, an exact principal-ideal/ideal-set counting equivalence and its regulator-based volume. The code exists in
\`Mathlib/NumberTheory/NumberField/CanonicalEmbedding/FundamentalCone.lean\` and \`NormLeOne.lean\`.
For the rank-one ideal model there is NO reason to rebuild the Dirichlet unit fundamental domain.

## 2. Stronger pinned mathlib result: one class's ideal counting asymptotic

\`Mathlib/NumberTheory/NumberField/Ideal/Asymptotics.lean\` already proves
\`NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop\`. For every number field K and every class C of its integral ideal class group,

\[
\lim_{T\to+\infty}
 \frac{\#\{0\ne I\subset\mathcal O_K:
            N(I)\le T,\ [I]=C\}}{T}
  = A_K,\qquad
 A_K=\frac{2^{r_1}(2\pi)^{r_2}R_K}
            {w_K\sqrt{|\operatorname{disc} K|}}>0.
\]

This is a CLASSWISE theorem, not merely the total Dedekind zeta result, and it uses the actual unit fundamental cone, principal ideal normalization, and regulator/discriminant geometry.

\`Mathlib/NumberTheory/NumberField/DedekindZeta.lean\` already uses
\`LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg\` to turn a nonnegative-coefficient linear counting asymptotic into a positive right-hand pole. The total Dedekind class number formula is established there. We reuse this Abelian theorem for EACH individual class, rather than invent a new Tauberian/pole axiom.

## 3. New proof sources along original p.421 critical path

### \`DivisorZetaIdealClassResidue.lean\`

For \`C : ClassGroup (𝓞 K)\`, define the ACTUAL coefficient
\[
 a_{K,C}(n)=
 \#\{0\ne I\subset\mathcal O_K :
       N(I)=n,\ [I]=C\}
\]
and \(\zeta_{K,C}(s)=\sum_{n\ge1}a_{K,C}(n)n^{-s}\).

The module derives the exact summatory coefficient identity
\[
 \sum_{1\le k\le n}a_{K,C}(k)
 =
 \#\{I\ne0:N(I)\le n,\ [I]=C\}
\]
with finite ideal-norm fibres and a constructed equivalence of counted subtypes. It then INVOKES the existing Mathlib classwise asymptotic and Abelian L-series theorem, deriving
\[
 \lim_{s\downarrow1}(s-1)\zeta_{K,C}(s)=A_K>0.
\]
The source assumes neither a positive pole, class counting, nor arbitrary unit-representative inequalities.

### \`DivisorZetaIdealClassArithmeticScaling.lean\`

For every real \(r>0\), the positive map \(t=rs\) transports the actual class zeta pole to
\[
 \lim_{s\downarrow1/r}(s-1/r)\zeta_{K,C}(rs)=A_K/r>0.
\]
The proof derives the exact \(1/r\) normalization using a right-neighborhood change of variables, not by assuming a source pole at \(1/r\). This matches the source's critical-abscissa CONVENTION in the rank-one ideal model.

## 4. Why this is important but not Faltings Z07 in general

The actual class ideal zeta counts ideals of the number field and admits a fundamental-cone reduction under the units of \(\mathcal O_K\). It is a genuine classwise analytic object, and its positive residue is now reduced to PROVED upstream Mathlib theorems.

However, Faltings p.421 counts effective **horizontal arithmetic divisors on a relative arithmetic curve** of a fixed divisor class via actual \(\mathcal O_K\)-integral global sections \(\Gamma(X,\mathcal L)\), modulo the scalar unit action and exceptional vertical \((-2)\)-curve identifications. The vector space \(H^0(X_K,\mathcal L_K)\) can have dimension \(h^0>1\). A rank-one ideal class zeta is NOT automatically its fixed-class divisor series, even when the original curve is geometrically well behaved.

The remaining special-to-general bridge is:

1. Identify true projective \(\mathcal O_K\)-module \(H^0(X,\mathcal L)\) (concurrent DRR+Faltings has made progress on the H0–Čech comparison and torsionfreeness) with its realified rank \(h^0[K:\mathbf Q]\) Hermitian lattice, preserving the original \(L^2\) norm and all real/complex weights.
2. Use MAIN'S ALREADY PROVED Euclidean lattice Poisson theorem on that actual lattice, while reducing the scalar unit action with pinned Mathlib's Dirichlet fundamental cone or its higher-rank vector analogue. Unlike the full lattice theta, the *unit-invariant Green series over ALL nonzero sections diverges* when K has positive unit rank.
3. Establish an exact \(K\)-unit quotient/original effective-Cartier-divisor correspondence and a source Green-norm comparison sharp enough to preserve the leading pole (the existing one-sided bound is insufficient). The horizontal divisor/vertical exceptional quotient is a genuinely geometric input.
4. Derive genuine fixed-class **meromorphic complex** continuation and residue. The class ideal result above yields only an explicit real right-hand residue for a rank-one model, not this full statement.

Thus Z07 remains **P (partial)**. The 74 obligations, especially the 39 missing ones, are NOT globally solved. No false assertion that a class number formula automatically proves Faltings's higher-rank Green zeta is made.

## 5. Focused validation

\`RequestProject/Verification/FaltingsZ07IdealClassResidueAudit.lean\` checks the names of the original upstream Mathlib producers and requests \`#print axioms\` of the new four endpoint declarations. It deliberately does NOT import \`RequestProject/Lattice/Poisson.lean\`, already available on the branch and on main, in order to keep this proof check narrow.

There is no Lean/lake executable in this runtime; no focused checker was run. The source contains no deliberately inserted \`sorry\`/custom \`axiom\`. This is **not a compiler or kernel certificate** and a check could still find elaboration errors. Do not merge or add the modules to the root until verified.
