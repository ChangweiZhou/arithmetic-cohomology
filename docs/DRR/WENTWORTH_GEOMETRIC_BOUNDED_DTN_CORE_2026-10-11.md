# Wentworth §3 — bounded geometric DtN−|D| on original smooth core

Date 2026-10-11. Based on the already-committed original geometric two-circle Wronskian and signed Haar coefficient bridge. This new milestone may coexist with parallel workers' original DtN symmetry and Fourier adjoint formalizations without editing those files.

## Actual theorem candidate

For any two genuine original compact-fibre coordinate circles a<b inside the same chart, and any vector v in the ORIGINAL smooth harmonic exterior real DtN domain at a, define

    Q_geom(v) = T_geom(v) - |D| v,

with |D| the full two-sided complex Haar Fourier multiplier and T_geom the original globally smooth geometric exterior DtN.

The new proof source derives

    ||Q_geom(v)||_{L²(dθ/2π)} ≤ [2/(b-a)] ||v||_{L²(dθ/2π)}.

There are no additional analytic hypotheses on the theorem statement. The argument is:

1. Take the ORIGINAL harmonic exterior representative of the actual geometric operator graph. Its real part is harmonic outside a strictly smaller original circle.
2. Its interior radius-a circle trace and exterior scaled normal agree EXACTLY with the original T_geom graph pair, using earlier original trace/normal lemmas.
3. The first harmonic Wronskian transports -∂t−|D|; the NEW growing harmonic Wronskian transports -∂t+|D|. Eliminating the outer normal yields the two-circle Fourier identity.
4. The original compact exterior flux theorem gives coeff_0(Q_geom(v))=0. For every n≠0, the pinned Real.self_le_sinh_iff gives the frequency-independent coefficient inequality from ONLY the two boundary values.
5. The actual two-sided Fourier lp² finite-sum bound/Parseval proves ||Q|| ≤ (2/δ)||inner value|| using the original geometric value-circle L² contraction, with δ=b-a.
6. The original cutoff-independence identities identify the physical radius-a remainder with the same harmonic field represented using the auxiliary outer coordinate cutoff.

This bypasses the *previous* missing outer normal regularity estimate for the smooth-core L² bound.

## Still not a full operator theorem

The source constructs a NORM BOUND on the ORIGINAL dense smooth exterior core. It does not yet construct its continuous linear extension on the entire real Haar L² subspace; show that the two-sided Fourier |D| preserves the real boundary subspace; identify the MINIMAL closed geometric DtN domain with D(|D|); or eliminate the weak Robin adjoint deficiency. The determinant/bosonization coefficient remains later.

## Certification and provenance

No Lean/lake toolchain or pinned Mathlib cache was available locally. This is an uncompiled source-level Lean theorem candidate, not a kernel check. The dedicated #print axioms consumer has not been run. No sorry/admit/axiom introduced in these two sources. No GitHub Actions minutes consumed. The branch update is optimistic-concurrency guarded and preserves concurrent unrelated files.


## Further same-day geometric operator sweep: canonical bounded remainder and maximal |D|

The forward mathematical frontier has been narrowed using a combination of
the parallel agent's original two-circle Wronskian/Parseval estimate
and the genuine partial Fourier Hilbert-adjoint analysis.

### Verified published source list (NOT yet kernel-compiled)

* \`WentworthCircleAbsDSymmetric.lean\`: genuine two-sided signed
  \(|D|\) is Hermitian-symmetric on the exact \(\ell^2\)-weighted
  Haar Fourier domain, retaining both positive/negative modes and
  the constant mode.
* \`WentworthCircleAbsDAdjointPair.lean\`: if a proposed adjoint
  pair \((f,g)\) satisfies
  \[
     \langle |D|u,f\rangle_H=\langle u,g\rangle_H
       \quad\forall u\in\operatorname{Dom}|D|,
  \]
  testing the ACTUAL signed Fourier basis yields
  \(g_n=|n|f_n\) for all \(n\in\mathbb Z\). Because \(g\in H\),
  the actual weighted sequence is square-summable. Thus
  \(f\in\operatorname{Dom}|D|\) and \(|D|f=g\).
* \`WentworthCircleAbsDPartialOperator.lean\`: construct the
  actual \`LinearPMap\` for two-sided \(|D|\). Its graph is
  literally the already established closed Fourier coefficient
  relation, and its domain exactly the original weighted domain.
  The operator has dense COMPLEX Haar domain.
* \`WentworthCircleAbsDSelfAdjoint.lean\`: compare the actual
  maximal Hilbert-adjoint graph with the two-sided Fourier graph
  using the previous coefficient tests. The reference Fourier
  multiplier \(|D|\) is consequently self-adjoint at source level.
  **This says nothing by itself about the geometric exterior DtN.**
* \`ComplexFibreGeometricExteriorDtNFourierDefectSymmetry.lean\`:
  the literal original surface \(Q_{\rm geom}=\Lambda_{\rm ext}-|D|\)
  has a symmetric REAL Haar pairing on the original smooth
  harmonic exterior core. This uses the true geometric mixed
  exterior Green theorem and the signed \(|D|\) Hermitian identity.
* \`ComplexFibreGeometricExteriorDtNBoundedExtension.lean\`:
  consume the independent original geometric estimate
  \[
       \|Q_{\rm geom}v\|_H
        \le \frac2{b-a}\|v\|_H,\qquad a<b,
  \]
  and the ALREADY PROVED density of original smooth harmonic
  exterior traces in the true real Haar boundary Hilbert space
  \(H_{\mathbb R}\). Mathlib \`LinearMap.extendOfNorm\`
  produces an ACTUAL continuous real-linear map
  \[
       \boxed{\;
       Q_{a,b}:H_{\mathbb R}\longrightarrow H_{\mathbb C},
       \qquad \|Q_{a,b}\|_{\rm op}\le\frac2{b-a}.
       \;}
  \]
  Here the complex codomain is explicitly regarded as an
  \(\mathbb R\)-Hilbert space. The bounded map agrees with
  \(\Lambda_{\rm ext}-|D|\) on EVERY genuine original smooth
  harmonic-exterior boundary datum.
* \`ComplexFibreGeometricExteriorDtNBoundedFormSymmetry.lean\`:
  extend the ACTUAL mixed geometric Green symmetry in BOTH
  arguments by the original dense real harmonic exterior core.
  The new \(Q_{a,b}\) satisfies
  \[
      \operatorname{Re}\langle v,Q_{a,b}w\rangle_H
       =\operatorname{Re}\langle w,Q_{a,b}v\rangle_H
       \qquad(v,w\in H_{\mathbb R}).
  \]
  Again, NO bounded \(Q\) is hypothesized.
* \`ComplexFibreGeometricExteriorDtNBoundedCanonical.lean\`:
  for two admissible auxiliary exterior circles
  \(b_1,b_2>a\), the operators \(Q_{a,b_1}\) and \(Q_{a,b_2}\)
  coincide, because their restrictions to the SAME actual
  densely defined geometric core are both the original
  \(\Lambda_{\rm ext}-|D|\). Thus the constructed bounded
  Fourier defect depends intrinsically on the inner original
  geometric circle, not on the auxiliary proof cutoff.

Each source has a separate \`#print axioms\` consumer.

### Exact remaining mathematical boundary (do not skip)

There are now two independently and correctly constructed objects:

1. the truly self-adjoint unbounded \(|D|\) on the COMPLEX
   Haar circle \(H_{\mathbb C}\), with full signed Fourier
   domain; and
2. the canonical bounded REAL-linear
   \(Q_{\rm geom}:H_{\mathbb R}\to H_{\mathbb C}\), which
   reproduces the actual punctured compact-surface
   \(\Lambda_{\rm ext}-|D|\) on the original dense real
   harmonic exterior domain and has symmetric real form.

This is **not** yet an assertion that
\(\overline{\Lambda}_{\rm geom}=|D|+Q_{\rm geom}\)
as self-adjoint operators:

* **Real-output gate:** prove that \(|D|\) preserves the
  original closed REAL-valued Haar subspace. Equivalently,
  prove the real-projection/conjugation compatibility for the
  full signed Fourier multiplier; the weight satisfies
  \(|-n|=|n|\), but this still requires the actual
  Haar Fourier/Lp comparison in Lean.
  Then \(Q_{\rm geom}\) preserves \(H_{\mathbb R}\)
  by density and genuine real geometric normals.
* **Graph-core gate:** prove that the original smooth
  harmonic-exterior boundary domain is a GRAPH CORE for
  the maximal Fourier \(|D|\) domain, or otherwise prove
  equality of the original MINIMAL closed geometric
  DtN graph and the graph of \(|D|+Q_{\rm geom}\).
  L² density alone is insufficient here.
* **Bounded perturbation:** after the two gates, prove (or
  instantiate a certified theorem) that the sum of the
  self-adjoint reference \(|D|\) and the truly bounded
  symmetric real \(Q_{\rm geom}\) is self-adjoint on its
  correct real weighted domain. This must be an actual
  source theorem with domain equality; avoid treating a
  conditional abstract spectral argument as a completed
  geometric self-adjointness result.
* **Wentworth 2.4/3.5 onward:** harmonic continuation,
  jump normalization, Fredholm/regularizer and
  determinant/bosonization constants remain separate.

### Certification honesty

GitHub commit/source existence is verified. The new files were
authored and published without a pinned \`lake\` build in this
runtime; their \`#print axioms\` consumers have not been executed.
In particular, this source milestone is **not** a Lean-kernel
proof that the geometric DtN is self-adjoint, and does not close
the original geometrically specific graph-core gate.
