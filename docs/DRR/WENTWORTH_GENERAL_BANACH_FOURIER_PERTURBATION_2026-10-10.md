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

**Verified.** [Focused GitHub Actions run #38080271572](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38080271572)
passed on the final executable proof-source checkpoint
`d72a946e7d47a17d56eb7e4c88dd8aa29984cdec` under pinned Lean 4.28.0
and locked Mathlib. The workflow compiled **3,119 Lake jobs** including all
four new mathematical producer files and the dedicated audit driver.
Exactly **27 `#print axioms` declarations** were checked. The union of
recursive axiom dependencies is exactly `propext`, `Classical.choice`,
and `Quot.sound`—no `sorryAx` or additional axioms.
The final proof-source SHA was checked after repairs to the unit inverse
coercion, lp² notation/squared-norm transport, graph denominator positivity,
and the shift's zero-frequency square nonnegativity. There were no remaining
compiler errors. A harmless unused simplification argument is the only
new module warning. This is a **focused** Lean source/import-closure check,
not a fresh full-repository build and not a geometric Wentworth theorem.

Reconciliation against moving `main@e40dd3ce47be5f304d0c0cf06f3b38767dde3ad7`
found the branch 16 commits ahead, zero behind, no overlapping file edits.
The concurrent accepted DRR/Faltings work remains untouched.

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

## Final accepted integration

**Merged:** [PR #25](https://github.com/ChangweiZhou/arithmetic-cohomology/pull/25)
as [`1c78b140b8556b372fe504d4b70251f4875cb081`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/1c78b140b8556b372fe504d4b70251f4875cb081),
whose parent is the verified concurrent DRR/Faltings checkpoint
`e40dd3ce47be5f304d0c0cf06f3b38767dde3ad7`.
The four new Lean proof files were merged unchanged from the successful
focused source checkpoint `d72a946e7d47a17d56eb7e4c88dd8aa29984cdec`.
Exactly 27 standard-only recursive axiom receipts and 3,119 successful
Lake jobs are recorded in [Actions 38080271572](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38080271572).
Faltings and DRR files remain present on `main`.
No fresh post-merge full-repository build or geometric surface theorem is asserted.
