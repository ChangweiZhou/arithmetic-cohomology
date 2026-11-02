# Forward Jorgenson iteration 3 — genuine infinite Jacobi theta series (2026-10-11)

Branch: jorgenson/forward-deligne-20261011.
Based on forward milestone 6433043. Paper: Jorgenson (May 30, 2019),
Section 2, Propositions 2.1–2.2, Theorem 2.4.

## Reused EXISTING pinned Mathlib — no new theta axioms

The repository uses Lean 4.28.0 with Mathlib
8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Mathlib/NumberTheory/ModularForms/JacobiTheta/TwoVariable.lean
already defines an actual integer-indexed complex theta tsum, proves
summability for Im τ>0 and provides the norm of each theta term.
Mathlib/NumberTheory/ModularForms/JacobiTheta/Bounds.lean contains
HurwitzKernelBounds.summable_f_int, F_nat_zero_le and F_int_eq_of_mem_Icc.
Mathlib/Analysis/Normed/Ring/InfiniteSum.lean handles products of two
absolutely summable complex infinite series.

New source: RequestProject/Jorgenson/ForwardJacobiSeries.lean.
Nine source-level theorem declarations, no sorry/admit/axiom. The
container HAS NO lean or lake: these are uncompiled proofs and cannot
be presented as Lean kernel-certified results.

## Mathematical result A — uniform infinite Gaussian

For t>0 and arbitrary real u, put
  G_t(u)=Σ_(m∈Z) exp(-πt(m+u)^2).
Then G_t(u)≤2/(1-exp(-πt)). Proof: use integer-periodicity to
choose r∈[0,1). Split Z into nonnegative indices and negative
successors. Mathlib's F_int_eq_of_mem_Icc gives
  G_t(r)=F_nat(0,r,t)+F_nat(0,1-r,t).
Mathlib F_nat_zero_le bounds each term by
 exp(-πt r²)/(1-e^{-πt}) and
 exp(-πt(1-r)²)/(1-e^{-πt}), respectively.
Both numerators ≤1. This is a genuine infinite-series estimate, not
a finite truncation, and is uniform even when |u|→infinity.

If A≽λ I on R^g, λ>0, Tonelli and termwise comparison yield
  Σ_(m∈Z^g) exp(-π(m+u)^T A(m+u))
    ≤ [2/(1-e^{-πλ})]^g.
The g-dimensional tensorization is mathematically proved but is not
a theorem in the new Lean file. Iteration 2 gives a different valid
constant ((1+e^{-πλ/4})/(1-e^{-πλ/4}))^g; use their minimum.

## Mathematical result B — actual infinite Fourier–Jacobi slices

For the genus-two complex period block Ω=[[B,c],[c,w]],
  T_(m,n)=exp(πi(m²B+2mnc+n²w))
    =jacobiTheta₂_term(m,nc,B)·jacobiTheta₂_term(n,0,w).
With Im B>0, the actual transverse m∈Z series is absolutely
summable. In particular the exact infinite-sum identity is
  S_n=Σ_(m∈Z)T_(m,n)
     =jacobiTheta₂(nc,B)·jacobiTheta₂_term(n,0,w),
and S_0=jacobiTheta₂(0,B). These are encoded in source.

Writing a=Im B>0, b=Im c, κ=Im w-b²/a>0, the complex modulus
has the exact real Gaussian square completion
  |T_(m,n)|=exp(-πa(m+nb/a)²)exp(-πκ n²).
The real Gaussian estimate above yields
  |S_n| ≤ [2/(1-e^{-πa})] exp(-πκ n²).
Therefore the full n∈Z sum converges absolutely and its tail
beyond |n|>N obeys
  ≤ [4/(1-e^{-πa})] exp(-πκ(N+1))/(1-e^{-πκ}).
The norm identity and outer summability remain the NEXT Lean gates:
they are proved mathematically here, not yet compiled.

## Mathematical result C — separating infinite product

For Im B, Im D>0, the exact, absolutely convergent theta sum
  Σ_(m,n∈Z) exp(πi[m²B+n²D])
    =jacobiTheta₂(0,B) jacobiTheta₂(0,D)
is encoded using Mathlib tsum_mul_tsum_of_summable_norm. This
completes the earlier finite separating factorization at the level of
real infinite theta series. The geometric limit family still requires
the period matrix comparison of Jorgenson Proposition 2.1.
In particular the nonseparating log-log term cannot simply be charged
to a separating node with nonzero limiting theta constants.

## Verification / honest scope

No Lean binary, no Lean compiler pass, no Github Actions used.
The companion local mpmath audit performed 1,440 independently
numerical checks at 65-digit precision: arbitrary shifts up to
|u|=1000, Gaussian tails, complex normal slices, Schur bounds,
outer-tail comparison and separating infinite product. All passed.

The source is free of explicit sorry/admit/new axiom declarations.
A syntax/comment/parenthesis static check passed. This is NOT
a substitute for Lean elaboration or #print axioms.

Missing for the next iteration: Lean proof of the termwise norm
Schur identity and outer n∈Z summability; Fin g→Z tensorization;
actual Fay period plumbing, theta-characteristic transport and
nonvanishing. Neither Theorem 2.4 nor 3.12/3.13 is certified yet.

Keep reverse branch untouched; it owns spectral degeneration, Mellin
and Quillen comparison. The meeting point is the genuine
nonseparating theta/volume producer in Theorem 2.4.
