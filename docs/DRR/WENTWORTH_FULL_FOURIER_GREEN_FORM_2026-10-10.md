# Wentworth §3 — full Fourier quadratic-form bridge and Woodbury iteration

Date: 2026-10-10. Current scope: Wentworth's 2008 bosonization paper,
§3 (especially Lemmas 3.3–3.4 and Proposition 3.5) and the attached
Wentworth addendum. This work starts from the checked, merged PRs
#30 (finite Green-positive Fourier preconditioner) and #31 (bounded
Hilbert Lax–Milgram coercivity).

## Key mathematical distinction: unbounded frequency operator

The genuine half-frequency space is the complete real Hilbert
`H=lp (fun n:ℕ => ℝ) 2`, with n=0 the separated constant mode.
The frequency multiplier `Nf(n)=n f(n)` is **unbounded**, so it is
not a continuous endomorphism `H→L[ℝ]H`. Instead, define the
actual quadratic-form domain

    FormDomain(f) := Summable (fun n => (n:ℝ) * (f n)^2)

and its energy

    q_N(f) := ∑' n, n * f_n^2.

A Green-positive exterior boundary correction `Q:H→L[ℝ]H`
has the explicitly stated geometric input

    ∀ f∈FormDomain, 0 ≤ q_N(f) + <Qf,f>.

This input is not an assumed harmonic inverse or spectral determinant.
It is, however, still an **external geometric Green identity** until
the true punctured-surface Dirichlet-to-Neumann map is constructed.

## Construction from the source's literal radial harmonic ODE

The already accepted source proves the exact scalar factorization

    k_t(n) = (1 - exp(-2*n*t)) / (2*n), n>0
    k_t(0) = 0,

for the literal cosh/sinh radial equation. The new diagonal operator is

    S_t(f)_n = sqrt(k_t(n)) * f_n.

The crucial estimate

    n*k_t(n) ≤ 1/2

was checked in merged PR #30. It gives for every f in all ℓ²,

    q_N(S_t f) = ∑' n n*k_t(n)*f_n² ≤ (1/2)||f||².

Thus `S_t(H)⊂FormDomain` holds without truncating frequencies.
Also `||S_t||≤1`; the scalar square root is nonnegative and
bounded. One proves `S_t†=S_t` by the *actual* lp² inner product
as a convergent series, and `S_t²=diag(k_t)`, reusing the previously
verified `radialDiagonalCLM` instead of postulating a new multiplier.

For any bounded (possibly highly noncommuting, nonsymmetric)
exterior Q satisfying the Green-positive form-domain hypothesis,
put

    U_t = I + S_t† Q S_t.

Lax–Milgram coercivity follows from

    <U_t f,f> = ||f||² + <Q S_t f,S_t f>
              ≥ ||f||² - q_N(S_t f)
              ≥ (1/2)||f||².

This is genuinely **all-positive-frequency and all-collar-time**
(`t≥0`), not the short-time Neumann series or the finite
Galerkin rank-nullity result.

## Target algebraic factor swap

The literal normalized harmonic transfer from accepted
`WentworthHarmonicQProducer.lean` is

    E_t = D_t (I + K_t),
    K_t = diag(k_t) Q,
    D_t(f)_n = exp(n*t) f_n,

on its weighted graph domain. We need inversion of

    A_t = I + S_t² Q.

Given the checked inverse of `U_t=I+S_t Q S_t`, the exact
Woodbury/Jacobson identity (valid in a noncommutative operator ring) is

    A_t^{-1} = I - S_t U_t^{-1} S_t Q.

The factor-swap lemma is verified by elementary polynomial identities:

    (I+XY)(I-XZY) = I+X(I-(I+YX)Z)Y,
    (I-XZY)(I+XY) = I+X(I-Z(I+YX))Y.

No commutation of Q with a diagonal Fourier multiplier is legal
or used. The bounded Woodbury inverse combines with the already
checked outward Fourier contraction `B_t=diag(exp(-nt))` to
derive an actual total inverse of the harmonic graph continuation

    E_t^{-1} = A_t^{-1} B_t.

## Endpoint/gating distinctions

Current source modules on this branch:
- `WentworthGreenWoodbury.lean`: ring-polynomial two-sided
  factor-swap and bounded Hilbert instance;
- `WentworthFourierGreenForm.lean`: `FormDomain`, `S_t`,
  lp² norm, adjoint, square, weighted energy and Lax–Milgram;
- `WentworthFourierGreenFormAudit.lean`: focused recursive
  kernel-axiom report.

**Kernel verification PASSED.** The final executable source at
[`f7841767939f01e06590e28d6971455425a2e532`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/f7841767939f01e06590e28d6971455425a2e532)
compiled under pinned Lean 4.28.0 and locked Mathlib in
[GitHub Actions run #38089769053](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38089769053).
The focused import closure built **3,133 Lake jobs** and recursively checked
all **26 listed `#print axioms` declarations**. The *entire union* of
axioms is exactly `propext`, `Classical.choice` and `Quot.sound`;
there is no `sorryAx`, custom axiom or unfinished theorem declaration.
The source is a finite file collection over the accepted project
infrastructure; this is a focused Lean build, not a full-repository
post-merge build or a geometric Riemann-surface theorem.

In particular, `greenHarmonicGraphEquiv` and the original literal
`harmonicPosition` are now connected by verified inverses for all
`t≥0`, under *only* the explicitly stated Green positivity on the actual
weighted form domain. No `norm Q<2` or `t*norm Q<1` appears in
this endpoint.

Geometric gaps remain distinct:
1. Identify the true boundary Hilbert space of the punctured
   Riemann surface with two-sided complex Fourier/Parseval,
   and separately handle the constant/mean-zero mode.
2. Construct the actual geometric exterior DtN operator
   `P_{R(1)}` and verify the Green quadratic form on its Sobolev
   trace domain using the outward normal.
3. Establish `P_{R(1)}=|D|+Q` with a legitimately bounded Q
   on this specific L² boundary space, or adapt the form framework
   if it does not have this mapping property.
4. Relate the derived harmonic coefficient inverse to the
   actual geometric extension `E_R(ε)^{-1}`.
5. Upgrade the accepted scalar trace-class weights to actual
   operator trace ideals, zeta regularization, and the BFK
   determinant gluing formula.
6. Only then derive the fully geometric Dolbeault insertion,
   bosonization and Quillen metric statements and the DRR bridge.

Wentworth's addendum supplies the constant reconciliations and
the corrected (pi-free) `a(g)+c_g+4(g+1)log(2π)=0`.
The repo already checked these; no new normalization claims are
made here.

The project must never turn the geometric input (2)–(4) into an
unproved global axiom and then call the full Wentworth theorem done.
