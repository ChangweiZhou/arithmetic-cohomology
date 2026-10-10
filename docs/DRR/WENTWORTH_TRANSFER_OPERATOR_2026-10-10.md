# Wentworth §3: from scalar Fourier ℓ¹ weights to an actual transfer operator

2026-10-10. Builds *only* on accepted Wentworth source on `main`.
The previous iterations established the literal harmonic Green graph,
an all-time Woodbury inverse on complete real one-sector ℓ² and a
collar-independent inverse bound
`‖E_t⁻¹‖ ≤ 1+2‖Q‖`, conditional on genuine weighted Green positivity.

## Mathematical target and source fidelity

Wentworth (2008) Proposition 3.5 includes the Fourier factor

    V (U⁻_ε)⁻¹ E_R(ε)⁻¹

in the Neumann jump relation. The accepted
`WentworthFourierTransferTraceBound.lean` already proves that the
TWO-SIDED absolute mass is

    m_two(ε,n) = 4(n+1)ε^(n+1)/(1-ε^(2n+2))

and satisfies `Σ_n m_two(ε,n) ≤ 4ε/(1-ε)^3`.
On the existing scalar summation index k (physical frequency k+1),
the one-orientation singular value is `m_two(ε,k)/2` and equals
`|(k+1)/uMinus(ε^(k+1),ε^-(k+1))|` for 0<ε<1.

**Constant-mode alignment:** The harmonic Hilbert space is indexed by
n=0 for the constant Fourier coefficient and n≥1 for the physical
frequency n. The ACTUAL CLM is therefore defined by
`(D_ε f)_0=0` and `(D_ε f)_n=w(ε,n) f_n` for n≥1, where
`w(ε,n)=2n ε^n/(1-ε^(2n))`. This zero-mode handling is proved
with `transferCLM_constant_zero` and the positive-mode scalar
identity `transferWeight_eq_abs_uMinus`. No artificial frequency-one
action on the constant coefficient is allowed.

The new source is intended to construct that Fourier multiplier as
an actual continuous linear operator on `H=lp(fun n:ℕ => ℝ) 2`,
not merely a scalar sequence of estimates. A completely general
bounded diagonal operator is established from nonnegative pointwise
weights and a quantitative ℓ² squared-sum comparison.

## Exact proposed endpoints

On 0≤ε<1:

    D_ε : H →L[ℝ] H,
    (D_ε f)_0 = 0,
    (D_ε f)_n = w(ε,n) f_n, n≥1,
    ‖D_ε‖ ≤ 2ε/(1-ε)^3.

Construct the previously checked literal harmonic Green inverse as
an actual continuous linear map `I_{t,Q}` by composing the
outward Fourier contraction with `greenNormalizedInverse`.
The required input remains explicit:

    GreenPositive(Q) :=
       ∀f∈{∑n n|f_n|²<∞}, 0≤∑n n|f_n|²+⟪Qf,f⟫.

For all t≥0 and all 0≤ε<1, the *one-sector real Fourier model*
remainder is

    R_(ε,t,Q) = D_ε ∘ I_{t,Q} : H →L[ℝ] H

with the operator norm bound

    ‖R_(ε,t,Q)‖ ≤ [2ε/(1-ε)^3]·[1+2‖Q‖].

The first factor tends to zero as ε↓0, uniformly in t. This is
a genuine operator-norm statement, not a formal scalar multiplication
under an assumed operator interpretation. The previous
`greenHarmonicGraphEquiv` identifies `I_{t,Q}` with the literal
real harmonic ODE continuation inverse, on the correct weighted graph
domain.

### Explicit limitations

- `D_ε` is the positive absolute transfer symbol on **one real
  positive-frequency sector**, not Wentworth's full `L²_0(S¹)` with
  both complex Fourier signs. The latter needs Parseval and
  orientation/sign transports.
- This proves an operator **norm**, not a trace/Schatten-1 norm.
  The existing summability of diagonal weights suggests nuclearity,
  but an actual trace-ideal interface and ideal composition estimate
  are still open.
- There is no constructed geometric Riemann-surface
  Dirichlet-to-Neumann map `P_{R(1)}`, nor a proof that it has
  the supplied bounded correction `Q`; the required geometric Green
  identity and Sobolev trace analysis remain separate.
- The full BFK determinant gluing and Dolbeault/Quillen
  interpretation are not claimed.
- Do NOT substitute operator-norm convergence for trace-norm convergence
  in any determinant-continuity argument.

## Verification boundary

Sources:
`RequestProject/Archimedean/WentworthFourierTransferOperator.lean`,
`RequestProject/Archimedean/WentworthFourierTransferRemainder.lean`,
and `RequestProject/Archimedean/WentworthFourierTransferOperatorAudit.lean`.

**Proof candidate, not kernel-checked.** GitHub Actions run
[#38091588206](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38091588206)
failed before any runner steps, and its rerun failed likewise. Several
unrelated repository workflows concurrently showed the same no-runner
failure. This is an infrastructure verification blocker; no Lean
compiler diagnostic is available for the new files. Do NOT treat this
as a kernel-check receipt or merge these modules without a successful
focused build and recursive `#print axioms` audit.
