# Wentworth §3: arbitrary small bounded mixing on the infinite Fourier graph domain

Date: 2026-10-10. Original base: `main@ab7e7650e51b42385819bc8a2b2f6dfe545454e2`.

## Scope and nonduplication

The already merged Wentworth modules prove the modewise scalar Fourier elimination,
the finite harmonic Green energy and mixed-mode inverse, the noncommuting finite
operator-valued jump identity, the honest unbounded infinite *diagonal* graph
domain, and one special infinite model with a *two-mode* off-diagonal block.
The newly merged DRR spectral and Faltings graph work is independent. This
iteration does not reproduce any of those theorems.

## Actual theorem program

### 1. Banach Neumann-series inverse

For an **arbitrary** real Banach space H and an **arbitrary** continuous linear
endomorphism K of H with operator norm < 1, construct the unit I+K from the
convergent Neumann series of -K in the Banach algebra of endomorphisms.
Prove both inverse equations and the quantitative inverse estimate

    ‖(I+K)⁻¹ y‖ ≤ ‖y‖ / (1 - ‖K‖),
    ‖(I+K)⁻¹‖ ≤ (1 - ‖K‖)⁻¹.

No inversion, closed range, finite rank, nilpotence, commutativity, diagonal
structure or Fredholm alternative appears as a premise. The only quantitative
analytic hypothesis is ‖K‖<1. It must be independently verified in any
eventual geometric application.

### 2. Actual Mathlib ℓ² bridge

The accepted diagonal Fourier files use `SquareSummable` on raw real
sequences. Show this condition is equivalent to Mathlib `Memℓp` at p=2,
construct the subtype bijection to the **complete** real lp² normed space,
and identify the squared norm with the sum of squares. Use the earlier
already checked diagonal multiplier B_t=e^{-nt} to construct a map on true
lp² and derive its contractivity from the checked sum estimate.

### 3. Arbitrary small mixing on the honest unbounded graph domain

Given t≥0, H=ℓ² and a bounded K with ‖K‖<1, define the (raw-output)
forward continuation by

    E_{t,K} f = D_t ((I+K) f),  D_t(h)_n=e^{nt} h_n.

Its **domain is explicit**, not implicitly all of ℓ²:

    Dom(E_{t,K}) = { f∈ℓ² | E_{t,K} f∈ℓ² }.

Define the inverse on every ℓ² output by the **constructed** formula

    B_{t,K} g = (I+K)⁻¹ B_t g,  B_t(g)_n=e^{-nt}g_n.

Prove both composition identities, the domain-to-lp² equivalence,
and the derived bound

    ‖B_{t,K} g‖ ≤ ‖g‖/(1-‖K‖).

This is a genuinely general small bounded perturbation theorem: K may
mix infinitely many frequencies; the inverse is not obtained by finite
rank-nullity and K is not assumed diagonal, symmetric or compact.

### 4. Actual infinitely many off-diagonal entries

Construct S:H→L[ℝ]H by

    (Sf)_0=0, (Sf)_n=f_{n+1} for n≥1.

Prove it is continuous with ‖S‖≤1 by directly comparing the infinite
square-sums. Then K=(1/2)S satisfies ‖K‖≤1/2<1, preserves the constant
mode, and has nonzero off-diagonal entries at **arbitrarily high**
positive Fourier frequencies: `(K e_{n+1})_n=1/2` for all n≥1.
This instantiates the general graph inverse with a concrete
infinitely frequency-mixing operator.

## Verification acceptance

All the above files are initially **unverified Lean candidates**. The
dedicated branch CI must compile its single audit import root on pinned
Lean 4.28 / Mathlib and report only propext, Classical.choice and Quot.sound
across the recursive `#print axioms` endpoints. A green check on a *prior*
source SHA does not validate later changed executable Lean sources.
Record exact final source SHA, focused CI run, job count, audit receipt
count and standard axiom union before marking a PR ready or merging.

## What this does not prove

These theorems address an abstract bounded perturbation of the unbounded
Fourier graph, **not** a derivation that Wentworth's actual geometric
exterior Dirichlet-to-Neumann boundary map has this representation or
the hypothesis ‖K_t‖<1. The concrete shift example is not self-adjoint,
and its t-independent perturbation is not represented as a solution of
the genuine radial harmonic ODE. Actual harmonic continuation requires
deriving the t-dependent normalized perturbation K_t from P_R(1),
its precise L² trace behavior, mean conservation, and independent
quantitative smallness or Fredholm estimates. Also still open:
circle Parseval/complex ±n identification, geometric trace-class
operator assembly, BFK determinant gluing and full arithmetic DRR.
