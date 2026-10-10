# Wentworth actual radial harmonic continuation from a bounded exterior normal perturbation

2026-10-10. Original base: [`main@dfdb0933`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/dfdb0933f4924c3e1a502d1e18a337a6d8d9ec08).

## New mathematical acceptance gate

The already merged Wentworth work established finite modewise cosh/sinh harmonic
ODEs, noncommutative finite Galerkin transfer and inverse, an honest infinite
diagonal ℓ² graph domain, one special two-mode infinite mixing block, and the
general **abstract** graph map `D_t(I+K)` with inverse `(I+K)^-1 B_t` whenever
an independently chosen bounded `K` satisfies `‖K‖<1`.

The outstanding problem was to show that such a `K_t` arises FROM actual
harmonic Fourier equations for a supplied exterior normal map, not merely
by choosing a convenient abstract perturbation.

## Derived harmonic Fourier producer

Let `H = lp (fun n : ℕ => ℝ) 2` be the accepted actual complete Hilbert
coefficient space. Supply **one time-independent continuous linear**
exterior perturbation `Q:H→L[ℝ]H`, and define the positive-frequency
initial outward normal map by `P_Q f(n)=n f_n+(Qf)_n` for `n≥1`.
At n=0 impose the conserved constant harmonic mode u₀(t)=f₀, v₀(t)=0.
Q need not be diagonal, finite-rank, symmetric, or commute with n.

The actual nonzero radial Fourier equation `u''_n=n² u_n` and initial
data `u_n(0)=f_n`, `u'_n(0)=n f_n+(Qf)_n` have the explicit solution

    u_n(t)=cosh(nt) f_n+sinh(nt)/n (n f_n+(Qf)_n)
          =exp(nt)[f_n+k_t(n)(Qf)_n],

where the **derived**, non-postulated normalized factor is

    k_t(n)=(1-exp(-2nt))/(2n),   n≥1;  k_t(0)=0.

For every n and every t≥0, `0≤k_t(n)≤1/2`, proven directly from
real exponential inequalities. Therefore the **actual bounded**
operator `T_t=diag(k_t)` on the Mathlib lp² Hilbert space satisfies

    ‖T_t‖≤1/2,     K_t=T_t∘Q,     ‖K_t‖≤‖Q‖/2.

This independently discharges the abstract Banach-Neumann hypothesis
`‖K_t‖<1` provided the supplied exterior Q satisfies `‖Q‖<2`,
uniformly in t≥0. (The condition is a meaningful analytic restriction
on Q; it is not asserted for the genuine geometric DtN.)

## Connection to previously checked graph-domain machinery

The literal harmonic trace from the already checked exact modewise
`harmonicModePosition` function is proved equal **coefficientwise** to
the accepted unbounded graph operator `D_t (I+K_t)` with this
derived `K_t`. Its time derivative is the literal velocity
`harmonicModeVelocity`, and both first-order ODEs are checked.

Defining the actual harmonic graph domain by square-summability of
the literal trace, the new code constructs a bijection onto all
Mathlib real lp² output via the genuine Neumann-series inverse

    harmonicInverse_t,Q(g)=(I+K_t)^-1 B_t g,

with a quantitative bound

    ‖harmonicInverse_t,Q(g)‖ ≤ ‖g‖/(1-‖Q‖/2).

This is not obtained by assuming an inverse or infinite Fourier
surjectivity. It explicitly reconciles the constant Fourier mode.

## Stronger short-collar theorem for arbitrary bounded Q

The scalar producer also proves `k_t(n) ≤ t` (for t≥0), using the
**original elementary exponential inequality**
`1-e^{-x}≤x`; no boundary-operator norm claim is imported.
The same real lp² sum argument now yields

    ‖T_t‖≤t,       ‖K_t‖≤t‖Q‖.

Thus a global condition `‖Q‖<2` is **not needed for a sufficiently
short collar**. For every bounded Q, the explicit positive time

    t_Q = 1/(1+‖Q‖) > 0

satisfies `t_Q ‖Q‖<1`. For every t≥0 with t‖Q‖<1,
the inverse of the **literal modewise harmonic solution** exists
on its weighted domain and obeys

    ‖harmonicInverse_{t,Q}(g)‖ ≤ ‖g‖/(1-t‖Q‖).

This is a meaningful result even if the geometric Q (once constructed)
has a large but finite operator norm. It does not establish a
uniform inverse across an arbitrarily long annulus or establish
the needed boundedness/normal map for a real punctured surface.

## New Lean modules (separate from DRR/Faltings and previous Wentworth proofs)

- `RequestProject/Archimedean/WentworthHarmonicQScalar.lean`: scalar k_t, zero mode, uniform half bound, exp/sinh normalization.
- `RequestProject/Archimedean/WentworthHarmonicQDiagonal.lean`: constructed continuous lp² diagonal multiplier, sharp half operator norm, derived K_t and bound.
- `RequestProject/Archimedean/WentworthHarmonicQProducer.lean`: actual infinite modewise harmonic ODE and exact equality with normalized graph continuation.
- `RequestProject/Archimedean/WentworthHarmonicQGraph.lean`: actual trace-domain equivalence, derived inverse, and Q-uniform bound.
- `RequestProject/Archimedean/WentworthHarmonicQShortTime.lean`: sharper k_t≤t bound, explicit positive collar for every bounded Q, and local inverse without global Q smallness.
- `RequestProject/Archimedean/WentworthHarmonicQAudit.lean` and `.github/workflows/wentworth-harmonic-q.yml`: pinned Lean build plus recursive axiom report.

## Honesty/geometry boundary

**This is a genuine harmonic coefficient model, not yet a geometric
Riemann-surface exterior Dirichlet-to-Neumann operator.** The paper's
actual `P_{R(1)}` has not been constructed or shown to obey
`P_{R(1)}=|V|+Q` with bounded Q and `‖Q‖<2` on the correct Sobolev
trace domain. Such a norm bound may not hold on an arbitrary surface,
and finite-rank and non-self-adjoint sample Q are not substitutes for
a geometric Green identity. The zero-mean invariance, both real
± Fourier branches/Parseval, analytic pseudodifferential trace estimates,
BFK determinant gluing and full DRR remain outside this result.

**Verification: PASSED.** [GitHub Actions focused CI #38082015737](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38082015737)
compiled the final executable Lean source at `7bdd2c565c43e1c3197a3dba16d6b9898c52b79a`.
The pinned Lean 4.28.0/locked Mathlib build passed **3,123 Lake jobs**.
All **38 listed recursive `#print axioms` endpoints** were reported,
with the union of axioms exactly `propext`, `Classical.choice`,
and `Quot.sound`. No `sorryAx`, custom axioms, `admit`, `sorry`,
or unsafe proof declarations occur in the five new theorem modules.
The new modules comprise `Scalar`, `Diagonal`, `Producer`, `Graph`,
and `ShortTime`; one harmless unused-variable linter warning was
reported in the scalar theorem and did not affect kernel checking.

The scope is a **focused** complete import-closure build and kernel audit;
no post-merge full repository build or geometric surface theorem
is claimed. The actual Riemann-surface exterior Dirichlet-to-Neumann
map still needs construction and an independent proof of a bounded
Q representation with the requisite Sobolev/Fourier trace behavior.

## Final accepted merge

**PR [#27](https://github.com/ChangweiZhou/arithmetic-cohomology/pull/27) merged** as
[`f05861acd8e99aa45fe4a22316362fb873882b23`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/f05861acd8e99aa45fe4a22316362fb873882b23).
The merge commit's parent is the checked Faltings-inclusive
`main@dfdb0933f4924c3e1a502d1e18a337a6d8d9ec08`.
The accepted executable source remains the successful focused
checkpoint `7bdd2c565c43e1c3197a3dba16d6b9898c52b79a`,
with only the documentation verification receipt added afterward.
The exact accepted evidence is **3,123 Lake jobs** and **38 standard-only
recursive `#print axioms` endpoints** in
[Actions 38082015737](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38082015737).
The concurrent DRR and Faltings modules were preserved, and
no fresh full-repository post-merge build is claimed.
