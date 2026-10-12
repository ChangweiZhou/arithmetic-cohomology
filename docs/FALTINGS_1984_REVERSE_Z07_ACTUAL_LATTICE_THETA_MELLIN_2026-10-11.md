# Faltings 1984 reverse Z07 — actual lattice Mellin and entire theta tails

**Date:** 2026-10-11. **Branch:** \`codex/faltings-branch\`. **Verification:** newly committed Lean source modules are WIP and have NOT been typechecked. No CI, no root import, no main merge. Main post-RR register remains 74 atomic assertions, with Z07 PARTIAL.

## Why this wave differs from the prior conditional chain

The old \`epstein_positive_pole_of_theta_Mellin_expansion\` theorem accepted three inputs:

1. \`hMellin\` — a source-shaped exact theta/Mellin identity with \(2/(c(p-N))\);
2. \`hRegular\` — an assumed finite limit of the theta Mellin tail at \(p=N\);
3. \`hFactor\` — Gamma/pi prefactor continuity.

The previous wave already derived Gamma continuity from pinned Mathlib. **This wave further constructs the actual lattice Gaussian Mellin identity and the entire large-\(t\) tail.** It also packages the regular part as an explicit function of two genuine lattices, removes the abstract \`hRegular\` hypothesis, and leaves exactly the **small-\(t\), full-lattice Poisson/dual-covolume transformation** as the missing structural identity for an ordinary Epstein lattice.

The arbitrary-unit-rank NUMBER FIELD and original Green/canonical norm problems are *further independent geometric/analytic obstacles*. This wave does not pretend a full-lattice Epstein pole is already Faltings' Green fixed-class pole.

## The actual Mellin identity, not an axiom

New \`RequestProject/Faltings/Calculus/DivisorZetaActualLatticeMellin.lean\` applies pinned Mathlib

\`Mathlib.NumberTheory.LSeries.MellinEqDirichlet.hasSum_mellin_pi_mul\`

to an actual discrete \(\mathbf Z\)-submodule \(\Lambda\) of a finite-dimensional real normed vector space. For \(N=\operatorname{rank}_{\mathbf Z}(\Lambda)\), define the genuine nonzero-vector theta function
\[
  F_\Lambda(t)=\sum_{0\ne v\in\Lambda}e^{-\pi t\|v\|^2}.
\]
For \(\Re z>N/2\), Mathlib's inverse-power lattice result proves \(\sum_{v\ne0}\|v\|^{-2\Re z}<\infty\), and the existing Gaussian lattice lemma proves \(\sum_{v\ne0}e^{-\pi t\|v\|^2}<\infty\) for each \(t>0\). The pinned general Mellin theorem then yields
\[
  \mathcal M F_\Lambda(z)=
     \pi^{-z}\Gamma(z)
     \sum_{0\ne v\in\Lambda}\|v\|^{-2z}.
\]
The \(\mathbf Z\)-lattice countability is explicit. No mathematical hypothesis equivalent to the above identity is supplied.

This identity initially holds only on the half-plane of convergence. It does NOT produce meromorphic continuation or the desired residue on its own.

## The large-t theta tail actually decays exponentially

New \`DivisorZetaLatticeThetaTail.lean\` derives from \emph{discreteness}, by taking a small open ball around the zero lattice point, the existence of \(m_\Lambda>0\) with
\[
 \|v\|\ge m_\Lambda \quad (0\ne v\in\Lambda).
\]
Thus, for every \(t\ge1\),
\[
 \begin{split}
 e^{-\pi t\|v\|^2}
   &\le e^{-\pi m_\Lambda^2(t-1)}
         e^{-\pi\|v\|^2},\\
 F_\Lambda(t)&\le F_\Lambda(1)
                e^{-\pi m_\Lambda^2(t-1)}.
 \end{split}
\]
Both sides use actual convergent Gaussian sums. No theta asymptotic or arbitrary hTail is assumed.

## Continuity and entire large-tail Mellin transform

New \`DivisorZetaThetaTailContinuity.lean\` applies pinned
\`continuousOn_tsum\` on every half-line \(t\ge a>0\), dominated by the *summable* theta majorant \(e^{-\pi a\|v\|^2}\). It derives continuity of \(F_\Lambda\) on \(t>0\) by choosing \(a=t/2\) locally. The cutoff
\[
   F_\Lambda^{\ge1}(t) =
   \begin{cases} F_\Lambda(t),&t\ge1,\\0,&t<1\end{cases}
\]
is locally integrable on \(t>0\): continuity on the positive half-line followed by restriction to the measurable \(t\ge1\) cutoff.

\`DivisorZetaThetaMellinEntireTail.lean\` then invokes pinned Mathlib
\`mellin_differentiableAt_of_isBigO_rpow_exp\`:
the cutoff is zero near \(0\), and exponentially decreasing at \(+\infty\), so
\[
 z\longmapsto
 \mathcal M F_\Lambda^{\ge1}(z)
   =\int_1^\infty F_\Lambda(t)t^{z-1}\,dt
\]
is entire. This conclusion NO LONGER needs an hLocal or hTail premise.

### Precisely where the Epstein pole now stands

The new \`DivisorZetaActualEpsteinRegularTail.lean\` defines for a primal and a putative Fourier-dual discrete lattice \(L,L^\vee\), \(c>0\), and \(N>0\),
\[
 R_{L,L^\vee}(p)=
   -\frac2p+
   \Re\mathcal M F_L^{\ge1}(p/2)+
   \frac1c\Re\mathcal M F_{L^\vee}^{\ge1}((N-p)/2).
\]
It DERIVES continuity and the finite right-hand limit of \(R\) at \(p=N\) from the proven entire tails, *including the second tail at Mellin parameter 0*. Thus, if one independently establishes the original theta functional equation and splitting identity
\[
 Z_L(p)=\frac{\pi^{p/2}}{\Gamma(p/2)}
 \left[\frac2{c(p-N)}+R_{L,L^\vee}(p)\right],
 \qquad p>N,
\]
then the exact **positive full-lattice Epstein pole** is now a conclusion with no independent \`hRegular\`, \`hTail\`, or \`hFactor\`:
\[
  \lim_{p\downarrow N}(p-N) Z_L(p)
    =\frac{2\pi^{N/2}}{c\,\Gamma(N/2)}>0.
\]

There is still one functional-equation/covolume producer, and the \(\Re\)-notation reflects this file's real-parametrized regular part; holomorphic continuation of \(Z_L\) in complex \(p\) requires using the full complex regular part, not just its real restriction.

## Remaining Z07 gates; do NOT merge or declare the paper solved

1. **Small-\(t\) structural theta inversion:** build actual Fourier-dual lattice \(L^\vee\) and prove
   \(\Theta_L(t)=c^{-1}t^{-N/2}\Theta_{L^\vee}(1/t)\)
   for the *non-diagonal* original section norm. **The original L²/Hermitian norm must first be realized as a positive definite quadratic form on the underlying real section space**; an arbitrary normed real vector space does NOT have a self-dual Gaussian Fourier transform. Coordinatewise diagonal theta from the previous wave is insufficient because diagonalizing a real quadratic form does not preserve the integral lattice.
2. **Integral section and K-unit quotient:** the concurrent team has now constructed the actual scheme-theoretic \(H^0\) / Čech unit-orbit equivalence and (under flatness) the cyclic-submodule quotient. The equality with effective Cartier zero divisors and exceptional \((-2)\)-component normalization remains open. For positive unit rank, the unquotiented invariant Green sum diverges, so a full-lattice Epstein formula CANNOT be used directly.
3. **Metric fidelity:** attach the true complex/real L² inner product, norm, Haar covolume, and the source Green norm comparisons to the above lattice/dual-lattice objects. Existing one-sided Epstein majorization does not establish a positive Green residue. The previously derived summable individual-orbit error criterion is sufficient but its premise may be too strong for the actual Green metric.
4. **Original meromorphic continuation:** the current Mellin-pole endpoint is a real right-hand residue. Full complex meromorphic continuation requires analytic holomorphy for the dual-primal theta regular term and continued source metric weight, and precise normalization at finitely many exceptional components.
5. **Formal verification:** these five new files and \`RequestProject/Verification/FaltingsZ07ActualThetaMellinAudit.lean\` were added only as UNCOMPILED source WIP. This environment cannot execute pinned Lean. No \`sorry\` or custom axioms were intentionally introduced, but the only acceptance criterion is successful focused compilation followed by kernel axiom closure, NOT source-only inspection.

This wave genuinely discharges the **large-t regularity predecessor** on an abstract but actual discrete lattice, and the **theta/Mellin half-plane integral identity**, while preserving the independent original geometric/analytic obstruction.

## Final mathematical caveat

The Gaussian Mellin integral and its exponential tail are valid for ANY finite-dimensional normed real space with a discrete Z-lattice, and were proved at that level. A Poisson transformation with a Gaussian dual quadratic form, however, requires the additional theorem that the source's global weighted L² norm is induced by a positive definite real inner product (after realifying the Hermitian metrics), and that its Fourier-dual lattice/covolume agree with the arithmetic section normalization. **Do not silently use the Fourier self-duality of Euclidean Gaussians for a general Banach norm.** The current Mellin-pole source accordingly keeps the exact small-t functional equation as a separately stated geometric-analytic hypothesis. This is a non-circularity/validity boundary, not a new proof obligation invented outside the paper's original metrics.

## Reuse correction from main — no new Poisson proof

After checking main at `bfffb76655dad92daef8c6facff1809e00f7b209`, **the general full-lattice Poisson summation is already present** in `RequestProject/Lattice/Poisson.lean` (its module header explicitly states the theorem for arbitrary full lattices in finite-dimensional real inner-product spaces; its source constructs lattice fundamental-domain Haar measure, covolume, dual-lattice Fourier characters, and a torus Fourier-series argument). This is stronger than our newly drafted diagonal theta products and eliminates the need for a separate non-diagonal Poisson proof.

**Reverse dependency correction:** treat `ArithCoh` lattice Poisson on `main` as an existing producer, not a missing Z07 obligation. The new diagonal theta, rank-two Tonelli and norm-lattice Mellin sources may be useful as supporting calculations but should NOT trigger further Poisson development. Only a narrow signature/normalization adapter from the accepted Poisson theorem to the specific Hermitian L² norm is potentially needed.

The remaining genuine Z07 gates **after importing/reusing main** are: (1) original relative curve global-section module → zero-divisor/Cartier class quotient, including vertical (-2) ambiguity and units, (2) the positive-unit-rank *unit-reduced* theta/Mellin mechanism rather than unquotiented Poisson, (3) original normalized L² and Green metric compatibility, and (4) proof of the original fixed-class positive simple pole and complex meromorphic continuation, not a one-sided Epstein bound. The branch's existing `DivisorZetaIdealClassResidue.lean` already gives a number-field ideal-class rank-one special model from pinned Mathlib's class asymptotics, so that must also not be rederived.
