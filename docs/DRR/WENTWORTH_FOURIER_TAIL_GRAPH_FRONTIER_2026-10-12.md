# Wentworth: source-only original Euler Fourier-tail / geometric H¹ frontier

Date: 2026-10-12. Write branch: \`codex/wentworth-branch\`.
Constraints observed in this iteration: **no new branch, no Lean/lake compilation,
no hosted CI**, no new \`axiom\` or \`sorry\` intentionally introduced.

## The actual geometric endpoint now isolated

The ORIGINAL compact complex-fibre data have the following source proof chain:

1. \`WentworthDirichletEulerTraceUniqueness\`: for original Euler solutions
   with the same disk restriction, the **real Haar circle trace** is
   independent of which minimizing representative is chosen.
2. \`WentworthDirichletEveryEulerOuterBound\`: hence EVERY such minimizer
   shares a fixed outer-circle L² bound, not just one selected minimizer.
3. \`WentworthFourierMinimizerUniformOuter\`: the SAME original constrained
   Euler minimizer has finite signed-frequency inner trace
   \(\operatorname{Tr}_a g_a=e^{(a-b)|n|}\operatorname{Re/Im}(e^{in\theta})\)
   and a radius-independent outer \(\operatorname{Tr}_c\) bound.
4. \`WentworthEulerSmoothExteriorThreeCircles\`: the original cutoff \(\chi\)
   and scalar \(\chi g_a\) realize ONE smooth real harmonic exterior on
   the strictly larger exterior of \(r>a\), agreeing with the completed
   \(\operatorname{Tr}_s,\operatorname{Tr}_b,\operatorname{Tr}_c\)
   at all three physical circles \(r<s<b<c\).
5. \`WentworthEulerExteriorFourierTailParseval\` and
   \`WentworthEulerExteriorThreeCircleTail\`: for every finite
   \(B\subset\mathbb Z\setminus\{n,-n\}\),
   \[
      \sum_{k\in B}|\widehat F_s(k)|^2
      \le \frac{2}{\pi}(s-a)\,\|\bar\partial g_a\|^2.
   \]
   This is a genuine simultaneous L² tail, not merely a separate
   estimate for each Fourier mode.
6. \`WentworthDirichletEulerEnergyBound\` and
   \`WentworthFourierEulerUniformTailFamily\` strengthen the right side
   to \(\frac2\pi(s-a)\|\bar\partial f_n\|^2\) with one FIXED original
   globally smooth prescribed Fourier datum \(f_n\) as \(a\nearrow b\).
   Crucially the original minimizer \(g_a\) remains fixed when the smooth
   cutoff radii \(r,s\) vary.
7. \`WentworthHarmonicThreeCircleCoefficients\` and
   \`WentworthHarmonicThreeCircleDerivativeBounds\` prove for each
   **nonzero signed frequency** \(k\) on an actual smooth harmonic
   collar \(s<b<c\):
   \[
     \widehat F_b(k)=
     \frac{\sinh(|k|(c-b))}{\sinh(|k|(c-s))}\widehat F_s(k)
     +\frac{\sinh(|k|(b-s))}{\sinh(|k|(c-s))}\widehat F_c(k),
   \]
   and
   \[
     |k|^2|\widehat F_b(k)|
     \le \frac{4}{(b-s)^2}|\widehat F_s(k)|
       + \frac{4}{(c-b)^2}|\widehat F_c(k)|.
   \]
   Frequency zero is handled without dividing by \(\sinh(0)\).

The strengthened uniform family producer now has the **same** \(F_{a,r,s}\)
at all three circles and simultaneously retains the \(\ell^2\) high-tail
bound, which removes the old mismatch of independent exterior witnesses.

## Actual next mathematical proof step, not yet accepted

Let \(\delta=b-a\downarrow0\) and fix \(c>b\). Choose, for small positive
\(\delta\), moving radii
\(r=a+\delta^6/4\), \(s=a+\delta^6/2\). Then
\(a<r<s<b<c\), \(s-a=O(\delta^6)\), and \(b-s\sim\delta\).

The source-level Parseval estimate gives
\(\|P_{\{n,-n\}^\complement}\operatorname{Tr}_s F\|
 \le C_n \sqrt{s-a}=O(\delta^3)\).
The three-circle second-derivative multiplier suggests
\[
\||D|^2 P_{\{n,-n\}^\complement}\operatorname{Tr}_b F\|
\le \frac4{(b-s)^2}
 \|P_{\{n,-n\}^\complement}\operatorname{Tr}_s F\|
+\frac4{(c-b)^2}\|\operatorname{Tr}_c F\|
= O(\delta)+O(1).
\]
The finitely many modes \(k=\pm n\) can be handled separately, giving a
**candidate uniform H² bound at the actual target circle**. Together
with the existing \(O(\sqrt\delta)\) REAL L² trace approximation,
\`WentworthFourierH2ToH1Interpolation\` would give joint H¹ convergence.

**Unproved remaining Lean producer:** implement the full signed-Haar
\(\ell^2\) weighted finite-set summation/Minkowski inequality, verify
the \(\delta^6\) rate and its nonzero-width conditions, then package
the true original smooth exterior graph-pair convergence. The bounded
geometric correction \(Q_\mathrm{geom}\) can transfer the Fourier H¹
convergence to actual exterior Dirichlet-to-Neumann normal convergence.
It is not legitimate to declare the geometric operator domain core
closed before this is proved.

## Still independent of the operator-core work

No result above constructs a trace-class geometric jump determinant or
shows its normalized limit \(1/2\); nor does it supply original BFK
Dirichlet determinant gluing, the evaluated Euclidean disk determinant,
A-period-normalized separating plumbing family, full Arakelov metric
asymptotics, or the Polyakov–Alvarez boundary anomaly. Wentworth
Proposition 5.1 and Theorem 1.3 remain conditional on those inputs.
The symbolic disk/jump/anomaly normalization algebra is not their proof.

## Verification boundary

Every new or modified producer in this iteration is a **source-only
candidate**. No kernel, recursive axiom, or selected Lean compiler
result is claimed. \`WentworthEulerFourierTailFocusedAudit.lean\`
contains **unexecuted** \`#print axioms\` requests. Previous
source-matched verification receipts apply only to their actual
recorded source hashes and must not be inherited by these files.
