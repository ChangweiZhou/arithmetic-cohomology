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


## Exact nuclear-series bridge to formalize next (NOT yet kernel-checked)

On the present real Hilbert coefficient space
`H=ℝ e₀ ⊕ ℓ²(ℕ_{≥1})`, define the one-mode orthogonal
projection for **n>=1** by

    P_n f = f_n e_n.

It satisfies `rank(P_n)≤1` and `‖P_n‖=1`.
For 0<ε<1, set `w_n=transferWeight(ε,n)≥0`.
The scalar result already checked on main and the explicit
constant-mode alignment give

    Σ_{n>=1} w_n
      = (1/2) Σ_{k>=0} twoSidedTransferSymbolWeight(ε,k)
      ≤ 2ε/(1-ε)^3.

Therefore the proposed operator series satisfies

    Σ_{n>=1} ‖w_n P_n‖ = Σ_{n>=1} w_n < ∞,

so it converges **absolutely in the Banach algebra of bounded
operators**. Evaluation on the Fourier coefficients proves its
sum is precisely the newly constructed `transferCLM`:
each coordinate receives exactly one nonzero rank-one summand.
For a finite frequency cutoff F,

    ‖transferCLM - Σ_{n∈F} w_n P_n‖
        ≤ Σ_{n∉F} w_n,

which tends to zero for increasing finite frequency exhaustions.

For the existing all-time harmonic inverse continuous linear map
`I_{t,Q}`, each `P_n ∘ I_{t,Q}` is rank at most one.
Absolute convergence under bounded right composition yields

    Σ_{n>=1} ‖w_n(P_n ∘ I_{t,Q})‖
        ≤ (Σ_{n>=1} w_n) ‖I_{t,Q}‖
        ≤ [2ε/(1-ε)^3] (1+2‖Q‖).

Thus the one-sector coefficient remainder admits an explicit
rank-one **nuclear presentation** with an absolutely summable
coefficient norm, without invoking a trace-class theorem by name.
Over real Hilbert spaces this is precisely the type of concrete
presentation from which a Schatten-1 bound can be derived, but the
project must first build the relevant operator-ideal/nuclear norm
interface in Lean. This handoff is a mathematical argument, NOT a
new formally checked declaration.

The full Wentworth circle has **two ± frequency orientations**.
After a genuine Parseval/realification equivalence and appropriate
zero-mean handling, the rank-one series is duplicated and the
two-sector bound becomes the paper's `4ε/(1-ε)^3`.
One must construct and verify that equivalence rather than silently
using the one-sector model as the full circle. The geometric
Dirichlet-to-Neumann map, its Sobolev correction Q and determinant
gluing remain further independent tasks.

## CI incident detail

The first workflow run failed at GitHub runner allocation (completed
without a runner name or any steps); rerunning failed the same way.
Subsequent pushed revisions have likewise yielded immediately
failed, step-free jobs, also observed in concurrent non-Wentworth
workflows. No tool-accessible compiler log exists for these runs.
The files and all theorems added in THIS PR remain proof candidates.
The **previous merged** Fourier Green and uniform-inverse modules,
however, retain their earlier successful kernel-check receipts.


## Iteration 2 candidate: explicit rank-one operator series

New proof-source modules, added without modifying any accepted Wentworth,
Faltings or DRR file:

- `WentworthFourierTransferNuclearCore.lean`: construct the real
  Hilbert-space coordinate projections `P_n f=lp.single 2 n (f n)`,
  prove `‖P_n‖≤1` using pinned Mathlib's `lp.norm_single` and
  `lp.norm_apply_le_norm`, and construct the weighted rank-one
  maps `w_ε(n)P_n`. Prove the physical-frequency zero mode is zero;
  prove summability both of operator norms and of the operator series
  in the Banach space `H→L[ℝ]H`, with bound
  `Σ_n ‖w_ε(n)P_n‖ ≤ 2ε/(1-ε)^3`.
- `WentworthFourierTransferNuclearIdentity.lean`: construct continuous
  coordinate and operator evaluation maps and use Mathlib's
  `ContinuousLinearMap.map_tsum` to commute evaluation with the
  operator-valued series. The stated target identity is

      (∑' n, w_ε(n) P_n) = transferCLM ε

  as equality of actual bounded operators on H, not merely
  equality of scalar weights.

This is an explicit **candidate norm-absolutely-summable rank-one
presentation**, not a formalized Schatten trace-norm theorem.
The new kernel-audit file imports these modules and prints recursive
axioms of their endpoints. A full successful CI is still required
before describing them as verified.

### Existing infrastructure reconnaissance

The pinned Mathlib (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`)
already provides `lp.single`, `lp.norm_single`,
`lp.norm_apply_le_norm`, `Summable.of_norm_bounded`, and
`ContinuousLinearMap.map_tsum`. These are used rather than
rebuilding standard `ℓ²` and Banach-series infrastructure.

The external [Lean-SNumbers](https://github.com/mario-ullrich/Lean-SNumbers)
project formalizes Pietsch s-numbers and inequalities; it targets a
different, newer Lean/Mathlib pin (Lean v4.33) and is not a ready
drop-in Schatten-1 library for this repo's Lean v4.28. No external
theorems or new dependencies are imported in this iteration.

### Still separate

The coefficient identity is for **one real positive-frequency sector**.
The full Wentworth proof still requires the ± complex Fourier Parseval
identification, the genuine Riemann-surface exterior DtN Green problem
and its bounded correction Q, operator-level trace-ideal norms (or a
verified nuclear-ideal interface), zeta-regularized determinant
continuity, and BFK gluing. No named hypothesis in this PR asserts
any of those desired conclusions.
