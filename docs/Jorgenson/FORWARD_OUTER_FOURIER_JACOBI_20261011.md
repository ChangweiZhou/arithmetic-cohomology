# Jorgenson forward iteration 4 — actual outer Fourier–Jacobi convergence

Date: 2026-10-11. Based on forward commit 3e011306. Source: Jorgenson, May 30 2019, Section 2 (Proposition 2.2 and Theorem 2.4).

## Actual missing step

Previous forward files established finite Schur completion and Mathlib's genuine complex Jacobi theta slices. This file targets a summable bound UNIFORM in the pinching mode n; that makes the whole complex Z×Z series absolutely convergent and permits Fubini.

New Lean file: RequestProject/Jorgenson/ForwardOuterSeries.lean. Eight sorry-free source-level theorem proofs, two definitions. They are NOT Lean-kernel verified because the runtime lacks Lean and Mathlib.

## Mathematical proof

For Ω = [[B,c],[c,w]], set
  a=Im B>0, d=Im c/a, κ=Im w-(Im c)^2/a>0.
The Schur identity is exact:

  a*m^2+2*Im(c)*m*n+Im(w)*n^2=a*(m+n*d)^2+κ*n^2.

The genuine complex theta summand satisfies

  |T(m,n)|=exp(-π*a*(m+n*d)^2)*exp(-π*κ*n^2).       (1)

Mathlib's already established shifted Hurwitz Gaussian tsum gives,
uniformly for all real n*d,

  Σ_m exp(-π*a*(m+n*d)^2) <= C(a),
  C(a)=2/(1-exp(-π*a)).                              (2)

Consequently

  Σ_m |T(m,n)| <= C(a)*exp(-π*κ*n^2),               (3)

and summing in n gives absolute convergence over all (n,m)∈Z².
Mathlib's summable_prod_of_nonneg and Summable.tsum_prod therefore yield

  Σ_(n,m) T(m,n) = Σ_n (Σ_m T(m,n)).                 (4)

The inner series is the previously defined actual pinchingSlice, and
the normal n=0 slice equals the lower-genus Jacobi theta.

Since n²≥|n| for n∈Z, the explicit mathematical tail estimate is

  |Σ_{|n|>N} pinchingSlice(n)|
    <= 2*C(a)*exp(-π*κ*(N+1))/(1-exp(-π*κ)),  N>=0. (5)

(5) is mathematically proved by a geometric-series comparison, but
has NOT yet been formalized in Lean. (1)-(4) are drafted as Lean proofs.

## Numerical audit and formal status

Companion test script forward_outer_series_audit.py: 527 tests passed
at 60-decimal-digit precision, checking the exact complex norm,
shifted Gaussian, inner and outer bounds, and independent rectangular
double summations. Numerical tests do not certify the Lean source.

Pinned library checks: Mathlib JacobiTheta/TwoVariable.lean,
JacobiTheta/Bounds.lean, Analysis/Normed/Group/InfiniteSum.lean,
Topology/Algebra/InfiniteSum/Real.lean and
Topology/Algebra/InfiniteSum/Constructions.lean.

No new theorem disguised as a structure field; no sorry/admit/axiom.
Lean elaboration and #print axioms remain unavailable here, and no
GitHub Actions were launched.

## Next critical gate and meeting point

Compile this module, prove quantitative (5) in Lean, and attach the
actual nonseparating plumbing-period expansion and appropriate theta
characteristic/nonvanishing assumptions. Then deliver a kernel-certified
instance of Jorgenson's Theorem 2.4 to the reverse agent's J2.4/J1.theta
interface. Do not import or duplicate its heat/spin/Mellin machinery.
