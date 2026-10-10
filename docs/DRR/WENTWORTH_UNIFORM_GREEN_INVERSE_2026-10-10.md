# Wentworth §3 — uniform Green inverse norm for all Fourier collars

2026-10-10. Independent next iteration on top of accepted, merged
[PR #33](https://github.com/ChangweiZhou/arithmetic-cohomology/pull/33),
which proved nonperturbative, all-`t≥0` invertibility on actual complete
real `lp²` for the *unbounded frequency quadratic-form domain*, given
an explicitly supplied Green-positive exterior form.

## Precise new quantitative endpoint

Let `S_t=diag(sqrt(k_t(n)))` be the fully checked square root
`S_t²=diag(k_t)`; let `Q` be any bounded real operator on H=ℓ²
with the source-side weighted Green positivity

    for all f with ∑ n n|f_n|²<∞:
       0≤ ∑ n n|f_n|² + <Qf,f>.

The accepted energy bound says `||S_t||≤1` and
`∑ n n|(S_t f)_n|² ≤ (1/2)||f||²`, independently of t.
Consequently the symmetrized operator

    U_t=I+S_t† Q S_t

satisfies `<U_t f,f> ≥ (1/2)||f||²`, and Lax–Milgram produces
the genuine inverse `U_t^{-1}`. The additional quantitative proof is:

    (1/2)||U_t^{-1}g||²
       ≤ <U_t U_t^{-1}g, U_t^{-1}g>
       = <g,U_t^{-1}g>
       ≤ ||g||·||U_t^{-1}g||.

If `U_t^{-1}g≠0`, division gives
`||U_t^{-1}g||≤2||g||`; otherwise the same inequality is trivial.
This yields the *operator* bound `||U_t^{-1}||≤2`.

The **checked** two-sided Woodbury formula from the prior PR states

    A_t^{-1}=I-S_t U_t^{-1} S_t† Q,
    A_t=I+diag(k_t)Q.

Together with `||S_t||≤1` this gives

    ||A_t^{-1}|| ≤ 1+2||Q||,

**uniformly in t≥0 without any smallness assumption on Q**.
Since the accepted `B_t=diag(exp(-nt))` is an everywhere-defined
contraction and the literal harmonic graph inverse is
`E_t^{-1}=A_t^{-1}B_t`, one obtains

    ||E_t^{-1}g|| ≤ (1+2||Q||) ||g||.

The `E_t` map itself is unbounded on its whole coefficient space;
this final norm statement is for the TOTAL INVERSE on the
correct weighted graph domain, not a false global bound for E_t.

## Source/verification

- `RequestProject/Archimedean/WentworthFourierGreenUniformBound.lean`
- `RequestProject/Archimedean/WentworthFourierGreenUniformBoundAudit.lean`
- `.github/workflows/wentworth-green-uniform-inverse.yml`

**Verified:** [GitHub Actions run #38090375817](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38090375817) completed **3,134 Lake jobs**, compiling the `WentworthFourierGreenUniformBound` proof module and dedicated audit on the pinned Lean/Mathlib toolchain at executable-source commit [`6b837152d824faad6e49a0c2205b0f5652d44d8b`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/6b837152d824faad6e49a0c2205b0f5652d44d8b). Exactly **four recursive `#print axioms` endpoints** report the union `propext`, `Classical.choice`, `Quot.sound` exclusively. No `sorryAx` or custom axiom; warnings, if any, do not affect the kernel check. Focused import-closure build only, not a fresh whole-repository post-merge build.

## Exact relation to Wentworth's Proposition 3.5

The accepted source modules already prove that the *scalar two-sided*
absolute Fourier weight of `V(U^-_ε)^-1` is summable, with
total bound `4ε/(1-ε)^3`. If the geometric exterior DtN map
and its inverse are independently realized on the correct circle
Hilbert space and the transfer symbol is realized as a trace-class
operator, the standard trace-ideal inequality would give a remainder

    || V(U^-_ε)^-1 E_R(ε)^-1 ||_1
        ≤ [4ε/(1-ε)^3] * [1+2||Q||],

tending to zero as ε→0. This is **not yet a checked theorem**:
the left-hand operator is still not geometrically constructed,
the trace-class bridge is not proved, and the source's actual
`E_R(ε)` has not been identified with the coefficient graph.

The geometric punctured-surface boundary trace (including complex
positive and negative frequencies), Green identity, bounded
`P_R(1)-|D|` correction, operator trace ideal/determinant
continuity, BFK gluing, Quillen metrics and arithmetic DRR
remain distinct outstanding requirements.
