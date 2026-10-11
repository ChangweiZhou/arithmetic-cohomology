# Faltings 1984, reverse Z07 (printed p.421): fixed-class pole, theta and unit quotient

**Date:** 2026-10-11. **Branch:** \`codex/faltings-branch\`, maintained in parallel with the forward team; no edits to accepted umbrella import, no main merge, no GitHub Actions or large builds. **All Lean sources below are UNTYPECHECKED WIP.** This report distinguishes a mathematically valid reduction from actual formal acceptance and from original-surface instantiation.

The post-RR register has 74 atomic assertions. Z07 is the missing fixed-class meromorphic continuation/positive-pole claim on printed p.421. This sweep works backward from its residue into specific independent analytical and arithmetic predecessors.

## 0. Source statement and its hazard

For a fixed Arakelov divisor class \(\bar D\), Faltings describes effective divisors using nonzero integral sections of \(\mathcal O(D)\) *modulo \(\mathcal O_K^\times\)*. At the infinite places the height is computed from the original Green/archimedean metric, with real/complex multiplicities. The printed discussion establishes a comparison with a lattice Epstein-type series and claims extension across its abscissa with a positive simple pole.

The earlier Z06 sources prove **conditional absolute convergence** for \(\Re(s)>h^0(D_K)/r\). They do *not* prove a residue: if \(0\le G(s)\le E(s)\) and \(E(s)\) has a positive pole, it is possible that \(G(s)\equiv0\). A one-sided Epstein bound is too weak, even qualitatively.

There is an additional structural problem: \(G\) is **unit-invariant**. When \(\operatorname{rank}\mathcal O_K^\times>0\), summing the same height over the unquotiented section lattice counts infinitely many equal positive summands. Consequently, the unquotiented Green section sum is infinite at every parameter, not an Epstein series with an ordinary simple pole. One must treat the unit quotient *before* Poisson/Mellin, or construct a compatible reduced fundamental domain.

## 1. What is now proved at source level

### Z07-A: analytic theta inversion from an existing Poisson theorem

New \`DivisorZetaDiagonalThetaPoisson.lean\` uses pinned
\`Real.tsum_exp_neg_mul_int_sq\` from
\`Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation\`.

For \(Q(x)=\sum_{i=1}^{N}a_ix_i^2\), \(a_i>0\), let
\[
 \Theta_{\mathbf a}(t)=\prod_{i=1}^N
  \left(\sum_{n\in\mathbf Z}e^{-\pi ta_i n^2}\right).
\]
The product proof DERIVES (rather than assumes)
\[
 \Theta_{\mathbf a}(t)=
  \prod_{i=1}^{N}(ta_i)^{-1/2}\,
   \Theta_{\mathbf a^{-1}}(t^{-1}).
\]
There is also the cubic \(\Theta_\mathbf Z(t)^N\) version. For arbitrary \(Q\), diagonalization over \(\mathbf R\) does **not** preserve the integer lattice; the non-diagonal lattice Poisson transformation remains a real mathematical obligation.

### Z07-B: actual lattice/product identification in rank 2

New \`DivisorZetaRankTwoThetaFubini.lean\` constructs a genuine Gaussian function on \(\mathbf Z^2\), then uses unconditional \(\mathbf R_{\ge0}\cup\{\infty\}\)-Tonelli:
\[
  \sum_{(m,n)\in\mathbf Z^2}
   e^{-\pi t(m^2+n^2)}
   =\left(\sum_{m\in\mathbf Z}e^{-\pi tm^2}\right)^2.
\]
The module uses \(\mathbb R_{\ge0}^{\infty}\) so it does not smuggle summability or an exchange-of-infinite-sums premise into the proof. A future step must prove real finite-valuedness for \(t>0\), pass to the real sum, and generalize from rank 2 / diagonal \(Q\) to general Gram matrices and true \(\mathcal O_K\)-lattices.

### Z07-C: the exact Mellin singularity and positive coefficient

For a positive quadratic form with full-lattice covolume \(c>0\), define
\[
  Z_Q(p)=\sum_{0\ne v\in\Lambda}Q(v)^{-p/2}.
\]
The standard theta/Mellin decomposition, initially \(p>N\), is
\[
 Z_Q(p)=\frac{\pi^{p/2}}{\Gamma(p/2)}
 \left[
   \frac{2}{c(p-N)}
   -\frac2p
   +\int_1^\infty(\Theta_Q(t)-1)t^{p/2-1}\,dt
   +c^{-1}\int_1^\infty
       (\Theta_{Q^\vee}(t)-1)t^{(N-p)/2-1}\,dt
 \right].
\]
The two theta tails decay exponentially for \(t\ge1\); once their analyticity and the Mellin exchange are **proved on the actual lattice**, the bracket's only pole at \(p=N\) is \(2/[c(p-N)]\).

New \`DivisorZetaMellinPoleCoefficient.lean\` proves the positivity and exact numerical coefficient, conditionally on that explicit Mellin formula and a regular tail:
\[
 \lim_{p\downarrow N}(p-N) Z_Q(p)
   = \frac{2\pi^{N/2}}{c\,\Gamma(N/2)}>0.
\]
**New refinement:** continuity of \(\pi^{p/2}/\Gamma(p/2)\) at \(p=N>0\) is now DERIVED using pinned \`Real.differentiableAt_Gamma\`; the Mellin endpoint no longer assumes a separate \`hFactor\`. It still requires the explicit Mellin integral identity and theta-tail regularity. No general meromorphic theorem is claimed by its real right-hand limit alone.

### Z07-D: correct number-field exponent normalization

In Faltings's source \(\mathrm{weight}(f)=\exp(-sr\,\lambda(f))\), while the full-real-lattice norm series has exponent \(-sr[K:\mathbf Q]\). Write \(k=[K:\mathbf Q]\), \(p=srk\), and \(N=k\,h^0(X_K,\mathcal O(D_K))\). Then the critical parameter is
\[
 \sigma=\frac{N}{rk}=\frac{h^0}{r}.
\]
New \`DivisorZetaMellinRescaledPole.lean\` derives the proper chain-rule factor:
\[
 \lim_{s\downarrow\sigma}
   (s-\sigma)Z_Q(rks)
   = \frac{1}{rk}
       \frac{2\pi^{N/2}}{c\,\Gamma(N/2)}.
\]
This is the FULL LATTICE Epstein residue in the original \(s\)-parameter. It is *not* the unit-quotient Green residue. A separate quotient-volume / torsion-unit normalization is needed.

### Z07-E: residue transfer requires real control of the error

New \`DivisorZetaResidueFromSummableGreenError.lean\` proves:
if \(G_s(q)\) and \(E_s(q)\) are summable over the SAME unit orbits \(q\) for \(s\) in a right neighborhood of \(\sigma\), and there is a single summable nonnegative majorant \(M(q)\) such that
\[
    |G_s(q)-c_0 E_s(q)|\le M(q)
\]
uniformly in \(s\) near \(\sigma\), then
\[
  \left|\sum_q G_s(q)-c_0\sum_q E_s(q)\right|
       \le\sum_q M(q)<\infty,
\]
so
\[
 \lim_{s\downarrow\sigma}
 (s-\sigma)\sum_q G_s(q)=c_0\,\rho_E>0
\]
provided \(\rho_E>0,c_0>0\).
This derives the whole-series error bound via \`norm_tsum_le_tsum_norm\`, not by assuming the desired zeta inequality. The positive \(c_0\) permits original covolume, metric and torsion normalizations.

**This is a sufficient condition, NOT an achieved source-theorem premise.** The previous Green/Epstein estimate is one-sided and does NOT imply the summable discrepancy. Depending on the original Green metric, the summable-error condition may be far stronger than necessary; it must not be asserted as an established geometric fact. Alternatives include uniform asymptotics of the reduced theta kernel and direct Mellin transform of the Green height.

### Z07-F: actual positive-unit-rank divergence

New \`DivisorZetaFullLatticeUnitDivergence.lean\` proves for any infinite group acting freely on one point that a positive invariant weight makes the unquotiented nonnegative infinite sum equal \(+\infty\). It also proves freeness of the unit orbit of a nonzero torsion-free module element.

New \`DivisorZetaNumberFieldUnitDivergence.lean\` instantiates this using the **actual Dirichlet unit group**, not an arbitrary group postulate:

- \`NumberField.Units.rank_modTorsion\`, \`Module.Free.infinite\` and \`QuotientGroup.mk_surjective\` derive that \((\mathcal O_K)^\times\) is infinite when its Dirichlet rank is positive.
- \`arithmetic_section_unit_log_mass_invariant\` from the previous Green module and the original number-field product formula shows the weighted Green logarithmic mass does not change under integral units.
- Under genuine torsion-freeness of a nonzero section, the full unquotiented positive Green section series equals \(\infty\).

This is a mathematical **no-go** for a naive full-lattice Epstein residue transfer when \(K\) has infinite unit group. The case of finite units (such as \(K=\mathbf Q\)) has a finite orbit-size correction, not this infinite divergence. The true quotient must be built before Poisson.

## 2. Reuse of existing repository geometry

Concurrent forward agents have made new real progress on original finite Cartier intersections, generic-disjoint supports, and DRR \(H^0\) models. No files from their track were overwritten. The relevant existing modules are

- \`RequestProject/DRR/Divisor/AffineChartSections.lean\`: actual line-bundle chart sections and localization, no need to invent a second global section theory.
- \`RequestProject/DRR/Divisor/CurveAcyclicH0Comparison.lean\` and \`CurveAcyclicModel.lean\`: geometric \(H^0\) and the normalized finite acyclic determinant model.
- \`RequestProject/DRR/Divisor/CurveSerreVanishing.lean\`: positive twists with globally generated sections and integral \(H^1\) vanishing.
- \`RequestProject/Faltings/Calculus/ForwardCartierMeetingGlobalSupport.lean\`: original finite intersection support and actual scheme-theoretic Cartier geometry.
- Existing \`DivisorZetaWeightedUnitBalance\`, \`DivisorZetaBalancedUnitOrbits\`, \`DivisorZetaActualUnitEpstein\`, \`DivisorZetaFixedClassFromUnitOrbits\`: bona fide numerical O_K-unit and Green/Epstein argument, but original \(H^0\) and metric adapters still missing.

**Do not** recast those as full original geometric identifications or cite generic theta/zeta theorems as a replacement for the explicit source equations.

## 3. Exact reverse frontier after this wave

\[
\boxed{
\text{Original Z07}
\ \Leftarrow\
\begin{cases}
\text{True unit-reduced arithmetic theta kernel + Mellin extension},\\
\text{Correct positive quotient/covolume residue},\\
\text{Two-sided asymptotic matching to the original Green weights},\\
\text{Geometric effective-divisor/unit-orbit correspondence}.
\end{cases}}
\]

The non-diagonal/lattice rank-N Poisson step, regularized theta tails, and integral-section model transport are the next actual producers. The full-lattice rank-N Poisson/Mellin identity is useful but NOT sufficient for positive-rank \(K^\times\)-unit quotients.

The all-class uniform envelope (Z13) remains conditional on original geometric realization. Our new Z07 results do not allow it to be marked done. Likewise Z06 requires an original \(H^0\) module and complete real/complex metric comparison for the already written complex half-plane proof.

## 4. Formal verification contract

\`RequestProject/Verification/FaltingsZ07ThetaMellinAudit.lean\` imports all seven new modules and lists exact \`#print axioms\` for the analytically distinct endpoints. The code is currently **uncompiled and unverified**. A static absence of \`sorry\`/custom \`axiom\` does not imply a Lean theorem has kernel acceptance. With the pinned toolchain/cached Mathlib, test each new module independently for no more than 280s and then run this audit. Avoid the project's 8k-module root build and do not trigger exhausted GitHub Actions.

**Coverage status:** Z07 remains **P — partial**, not W/completed; no original full fixed-class positive pole has been proved. Existing post-RR count remains 74. The original paper's meromorphic *complex* claim remains strictly stronger than the right-hand real pole derived conditionally here.


## 5. Concurrent critical-path convergence and signature repair

While this sweep proceeded, the shared branch gained three relevant,
independently authored WIP producers:

1. \`DivisorZetaGeometricH0UnitOrbit.lean\` constructs the TRUE
   projective arithmetic curve's \(H^0\) unit-orbit type using
   \`HR (baseHom C.f) L 0\) and its existing Čech \(H^0\) linear
   equivalence. An orbit-series transport identity is derived from
   that equivalence. This closes the **type-level** original \(H^0\)
   adapter; it does **not** produce effective Cartier divisors from
   those orbits or the original Green metrics.
2. \`DivisorZetaCyclicSectionUnitCriterion.lean\` derives, under
   actual \(\mathcal O_K\)-torsion-freeness, the equivalence between
   nonzero-section unit orbits and nonzero cyclic submodules
   generated by those sections. The equivalence is *not* yet equality
   of section-zero Cartier divisors modulo exceptional components.
3. \`DivisorZetaMellinToGreenReverse.lean\` composes the conditional
   Mellin coefficient, \(s\)-rescaling, unit-orbit Epstein
   identification and uniformly summable *termwise* Green error.
   The resulting exact positive real right-hand Green residue is
   an OUTPUT, not a premise. Its geometric/Mellin inputs are still
   unproved. **Signature reconciliation in this sweep:** the file
   initially passed an obsolete \`hFactor\` premise to the Mellin
   coefficient theorem. Our latest Mellin lemma proves Gamma
   prefactor continuity independently, so the composite was updated
   to eliminate that parameter at both named endpoints and call the
   current theorem correctly.

The concurrent agent's checker is
\`RequestProject/Verification/FaltingsZ07MellinToGreenAudit.lean\`.
Our distinct theta/unit arithmetic checker is
\`RequestProject/Verification/FaltingsZ07ThetaMellinAudit.lean\`.
Neither has been executed by a pinned Lean toolchain.

### Finite integral-unit correction

New \`DivisorZetaFiniteUnitOrbitFactor.lean\` constructs, for a
finite group \(G\) acting freely on \(X\), a genuine equivalence
\((X/G)\times G \simeq X\), and derives by unconditional
\(\mathbb R_{\ge0}^{\infty}\) Tonelli that for positive
unit-invariant weights
\[
   \sum_{x\in X}w(x)
      =|G|\sum_{q\in X/G}w(q_{\mathrm{rep}}).
\]
The theorem is also instantiated for the true finite unit group
\((\mathcal O_K)^\times\) acting on nonzero integral sections when
the section module is torsion-free at each nonzero element.

This gives the **exact residue orbit-count factor \(1/|G|\)** in
finite-unit cases once the full-lattice theta residue and original
norm identification are supplied. Over \(\mathbf Q\),
\((\mathcal O_{\mathbf Q})^\times=\{\pm1\}\) has order 2, hence the
positive-integer rank-one model's residue is half that of the full
nonzero integer-lattice zeta. (This arithmetic specialization is
described mathematically; the module's theorem is parameterized
by any finite unit group.)

For positive unit rank the opposite phenomenon holds: the full
unit-invariant Green sum is infinite, and there is NO constant
finite multiplicity factor. This distinction is intrinsic, and
must not be blurred by using a full Epstein pole for all number
fields.

## 6. Current unchanged accepted status

The 74-item register's Z07 stays **P (partial)**. The conditional
right-hand residue composite, rank-two Fubini, diagonal theta
inversion, Gamma prefactor continuity, normalization factors,
and number-field unit obstruction make substantive progress,
but **do not amount to complex meromorphic continuation on the
original arithmetic divisor-series quotient**.

The remaining non-circular critical path is:
  actual Cartier zero-divisor/section-unit orbit equivalence
  (including exceptional \((-2)\) components);
  unit-reduced \(H^0\) archimedean theta and its Poisson/adelic
  formula (general positive rank and non-diagonal lattice);
  normalized Mellin tail holomorphy and genuine positive residue;
  Green-weight asymptotic sufficiently sharp to preserve the pole
  (the one-sided bound is not enough);
  finally the original global class summation.

Source-level commits are marked \`[skip ci]\`. No main merge,
accepted root import, Lean compilation or kernel-axiom success
is claimed.
