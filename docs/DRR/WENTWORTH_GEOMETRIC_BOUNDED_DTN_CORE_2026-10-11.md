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
