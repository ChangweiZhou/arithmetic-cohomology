# Wentworth real \(H^1\) DtN core: source checkpoint (2026-10-12)

**Existing branch only:** \`codex/wentworth-branch\`. This checkpoint reflects
source commits only. **No Lean/lake compilation, CI workflow, kernel check or
recursive axioms audit was performed.** No new Git branch was created.

## Mathematical source result

The candidate endpoint \`RequestProject/Archimedean/WentworthOriginalGeometricH1CoreClosed.lean\`
proposes the unconditional original real-Haar graph equality

\[
\operatorname{Graph}(\overline{\Lambda_{\rm ext}^{\rm original}})
=\{(v,\,|D|v+Q_{\rm geom}v):
     v\in D(|D|)\cap L^2_{\mathbb R}(S^1)\}.
\]

Here \(\Lambda_{\rm ext}^{\rm original}\) is the ORIGINAL real
compact-surface harmonic exterior DtN (not a freely supplied model),
\(|D|\) is the genuine TWO-SIGNED Fourier multiplier on normalized
Haar \(L^2(d\theta/(2\pi))\), and \(Q_{\rm geom}\) is the previously
constructed bounded real correction from the ORIGINAL two-circle
Wronskian/Parseval estimates.

The domain equality is no longer present in the theorem's
**hypotheses**: the source proof attempts to discharge the earlier
real Fourier cosine/sine lifting premises.

### New producer chain

1. \`WentworthSignedHaarH2WeightedSummation.lean\`: coefficient-wise
   \(|k|^2\)-bounds give \(\ell^2\) membership of the actual twice
   weighted signed Fourier sequence and a complete Hilbert \(H^2\)
   norm inequality.
2. \`WentworthSignedHaarH2TailSummation.lean\`: split finite Fourier
   sums into the two signed exceptional modes \(\{n,-n\}\) and the
   complement. The genuine tail \(\varepsilon\) is multiplied by the
   collar loss; the prescribed nonzero low-mode amplitude is not.
3. \`WentworthOriginalExteriorH2FromTail.lean\`: attach the weighted
   \(\ell^2\) theorem to the REAL original smooth harmonic exterior,
   its chart values, and genuine three-circle Laplacian/Wronskian.
4. \`WentworthQuarticCollarRadius.lean\`: select
   \(r=a+(b-a)^4/2,\ s=a+(b-a)^4\), for
   \(0<b-a\le1/2\). Then \(a<r<s<b\), \(b-s\ge(b-a)/2\) and
   \((s-a)/(b-s)^4\le16\).
5. \`WentworthDirichletEveryEulerTargetApprox.lean\`: **every**
   original constrained Euler witness has target squared \(L^2\)
   error bounded by \((2\pi)^{-1}16(b-a)\|D f\|^2\), not merely a
   separately selected minimizer.
6. \`WentworthFourierEulerQuarticUniformH2.lean\`: the SAME original
   smooth harmonic exterior \(F_a\) has a radius-independent
   \(\||D|^2\operatorname{Tr}_bF_a\|^2\) bound and the preceding
   genuine target \(L^2\) error.
7. \`WentworthSignedHaarH2H1Quantitative.lean\` and
   \`WentworthFourierEulerQuarticH1Approx.lean\`: the original true
   signed-Haar interpolation gives
   \[
   \||D|\operatorname{Tr}_b F_a-|D|v_n\|^2
    \le \sqrt{C(b-a)}
       \big(\sqrt{M_2}+\||D|^2v_n\|\big).
   \]
   Thus the *same* geometric field approximates both boundary value
   and Fourier normal in the joint graph norm.
8. \`WentworthGraphClosureFromTwoRates.lean\`: a genuine product
   Hilbert-space closure lemma for simultaneous error bounds,
   proved using \(\delta_m=\delta_0/(m+1)\), square-root
   continuity and the original joint witnesses.
9. \`WentworthOriginalExteriorCorrectedGraphPair.lean\`: each
   ORIGINAL smooth harmonic exterior satisfies the actual DtN
   graph law
   \((\operatorname{Tr}F,\ |D|\operatorname{Tr}F+
   Q_{\rm geom}\operatorname{Tr}F)\in\operatorname{Graph}(\Lambda)\).
   The normal coordinate comes from the ORIGINAL smooth exterior
   normal, not a chosen extension.
10. \`WentworthOriginalGeometricFourierModeClosure.lean\`: combine
    the previous two results to place each corrected REAL Fourier
    mode into the minimal original graph closure.
11. \`WentworthOriginalGeometricH1CoreClosed.lean\`: instantiate
    cosine and sine independently, discharge the two-mode lift
    premise and invoke the previously proved joint real-Fourier
    graph core.

## Verification status and caveats

**This is a new source-level proof candidate, not a Lean theorem
established by the kernel.** The critical chain includes newly
authored theorems and manipulates subtle proof-dependent
Haar/Sobolev domains. The next permitted verification phase must
first elaborate the focused modules individually, inspect the
full recursive \`#print axioms\` results, and repair any errors.
The file \`WentworthOriginalGeometricH1CoreClosedAudit.lean\`
contains the UNEXECUTED audit requests.

A source-only static check of the new H²→H¹ chain found no missing
\`RequestProject\` module import and no actual top-level
\`sorry\`/\`admit\`/\`axiom\` declarations in the inspected new code.
A bare word “axiom” occurred inside a comment, not as a declaration.
This static check does NOT validate Lean syntax, types, theorem
dependencies or mathematical semantics.

## Independent genuinely open paper endpoints

The source-level real \(H^1\) core, even if later kernel-verified,
does NOT by itself finish Wentworth's bosonization coefficient.

- **Complexification:** attach the original real-Haar bounded
  outer restriction \(E_R^{-1}\) to an actual complex-linear map
  on the full two-sided complex Haar space; preserve zero mode.
- **Trace-class / determinant:** identify the full geometric jump
  remainder with the signed-Haar composed rank-one nuclear series
  and develop the trace-class/Fredholm or relative-zeta determinant
  comparison with continuity of the regularized determinant.
  Operator-norm smallness alone is insufficient.
- **BFK spectral gluing:** actual Dirichlet Laplacian boundary
  spectra, disk determinant and area/length/zero-mode terms.
- **Original plumbing geometry:** separating geometric family,
  A-period-normalized Abelian forms, Arakelov canonical metrics,
  uniform neck estimates and Polyakov–Alvarez boundary anomaly
  including the constant \(-1\).
- **Bosonization normalization:** only after these geometric
  inputs can the existing conditional forward/reverse constant
  calculations be instantiated.

Do not misclassify symbolic normalizations, conditional theorems
or source-only operator comparisons as completed Wentworth
bosonization.
