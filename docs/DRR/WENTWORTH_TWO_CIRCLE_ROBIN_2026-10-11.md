# Wentworth §3 — two-circle original geometric Robin estimate

Date 2026-10-11. Branch codex/wentworth-branch. Parent 0d8c503c7f7a1e8e9698678c2789b1560ebc6296.

## Critical improvement

The previous path attempted to control an exterior normal derivative at an OUTER circle using the L² norm at the INNER circle. The genuine harmonic collar has a shorter route that avoids this derivative estimate altogether.

For a nonzero frequency λ=|n| and collar width δ=b−a>0, the original compact surface's real cosine/sine tested harmonic exterior u obeys the new exact two-boundary relation

    sinh(λδ) R_{n,L}(u,a)
       = λ (exp(−λδ) V_{n,L}(u,a) − V_{n,L}(u,b)),

where V_{n,L} is the actual real boundary-value angular integral and R_{n,L} is the actual normal-minus-|n| Robin integral. This identity is derived from TWO previously constructed genuine harmonic Wronskians, one using the decaying test and one using a newly constructed growing test. No abstract Q or unproved elliptic regularity is a premise.

The pinned Mathlib lemma Real.self_le_sinh_iff yields, uniformly over ALL nonzero signed n,

    |R_{n,L}(u,a)| ≤ (|V_{n,L}(u,a)| + |V_{n,L}(u,b)|)/δ.

The development proves the same identity and bound for the ACTUAL signed complex Haar-L² Fourier coefficients of the smooth collar remainder, including its exact 1/(2π) probability-Haar normalization and ±n modes.

Separately the original compact-surface exterior circle L² contraction, together with the proved cutoff-independence of genuine circle values, gives

    ||trace_b f||_H ≤ ||trace_a f||_H

for independent physical chart cutoffs and one original smooth real harmonic exterior f.

## Why this matters

The RHS of the two-boundary estimate consists entirely of boundary VALUES, not the outer normal. Thus the previous outer-normal regularity bottleneck is replaced by a finite-width harmonic boundary interpolation identity and a concrete Parseval step. If one shows zero-mode cancellation for the original geometric Q (the prior original exterior flux theorem already does this), summing the two-sided squared coefficient estimates should yield the CORE-LEVEL quantitative estimate

    ||Q_geom(a) f||_H ≤ (2/δ) ||f||_H,

on the original smooth harmonic exterior domain, for any fixed collar width δ available within the geometric chart.

That final global inequality and its bounded real-subspace extension are NOT yet claimed by the new Lean declarations. The new sources stop at the mathematically verified on-paper signed coefficient bound and original value contraction.

## Exact remaining formalization gates

1. Wire the signed two-circle coefficient theorem to Q_geom for every original exterior DtN graph witness (the earlier coefficient bridge already identifies the geometric normal and |D|).
2. Exclude n=0 using the existing original compact exterior zero-normal-mean theorem.
3. Apply full two-sided Parseval/Minkowski or the already pinned lp² finite-sum inequalities, to derive ||Q_geom f||≤2/δ||f||.
4. Extend Q_geom from dense original real boundary domain to a bounded operator on real Haar L², and compare its closure domain with D(|D|). Then return to the exact Robin adjoint deficiency.

## Verification

These modules are uncompiled source candidates. There is NO Lean/lake executable or pinned Mathlib cache in the local runtime. The new source and the dedicated recursive #print axioms consumer contain no sorry/admit/axiom placeholders. No GitHub Actions minutes have been used.
