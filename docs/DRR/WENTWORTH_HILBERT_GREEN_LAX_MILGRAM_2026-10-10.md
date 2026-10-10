# Wentworth Hilbert Green coercivity: checked Lax–Milgram bridge

2026-10-10. Follow-up to the accepted finite preconditioner (PR #30).

## Exact formal theorem

For an arbitrary **complete real inner-product space** H and bounded real-linear
endomorphisms N,S,Q : H →L[ℝ] H, suppose:

1. Green quadratic form is nonnegative:
   `∀ y, 0 ≤ ⟪N y + Q y, y⟫_ℝ`.
2. The frequency-filter inequality holds independently:
   `∀ x, ⟪N (S x), S x⟫_ℝ ≤ (1/2) ‖x‖²`.

The proof does **not** require symmetry, finite rank, spectral
diagonalization or smallness of Q. It constructs the actual operator

    U := I + S† Q S

and establishes the quantitative coercivity

    ⟪U x, x⟫_ℝ ≥ (1/2)‖x‖².

Using the genuine continuous bilinear form
`B(x,y)=⟪U x,y⟫_ℝ`, the proof checks `IsCoercive B` and applies Mathlib's
Hilbert-space Lax–Milgram theorem to construct a continuous linear
equivalence `H ≃L[ℝ] H`. A **separate checked identification** proves
that this equivalence's forward map is definitionally the literal U,
so U is surjective and injective. This is a complete Hilbert-space
surjectivity result, NOT finite rank-nullity on a cutoff.

## What remains before Wentworth's geometric Proposition 3.5

- The currently supplied N is a **bounded** map. The intended full
  positive-frequency Fourier multiplier N_n=n is unbounded on ℓ²,
  and its Green positivity must be formalized on Dom(N^{1/2}).
  One must separately construct the diagonal S_t with
  `s_t(n)^2=k_t(n)` and show `S_t H ⊆ Dom(N^{1/2})`,
  using the checked scalar inequality `n k_t(n) ≤ 1/2`.
- Next derive an everywhere-defined inverse of the nonsymmetric
  `I+S_t²Q` from that of `I+S_t† Q S_t`, using a checked Woodbury
  or algebraic factor-swap identity. This step is NOT in the present
  Hilbert file.
- Finally, a punctured Riemann surface must produce its actual
  Dirichlet-to-Neumann operator, correctly normalized Fourier
  and zero-mean boundary spaces, Green identity, and bounded correction
  Q (if such an L² representation holds). Trace-ideal convergence,
  zeta determinant continuity, BFK gluing, and Dolbeault/Quillen
  insertion remain independently unproved.

These assumptions are explicit **mathematical inputs** and do not
presuppose the desired invertibility.

## Kernel evidence

- Source: `RequestProject/Archimedean/WentworthGreenHilbertLaxMilgram.lean`.
- Audit: `RequestProject/Archimedean/WentworthGreenHilbertLaxMilgramAudit.lean`.
- [CI #38088054281](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38088054281)
  completed **3,127 Lake jobs** under the pinned Lean 4.28.0 toolchain
  and locked Mathlib; eight `#print axioms` declarations had recursive
  axiom dependencies only `propext`, `Classical.choice`, `Quot.sound`.
  No `sorryAx`, custom axiom, or unfinished proof declaration.
- Verified executable source commit:
  [`35dd9a85dc8f47b383535eb83df71e5f4352a8d1`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/35dd9a85dc8f47b383535eb83df71e5f4352a8d1).
  The first attempt lacked an inner-product namespace; the second
  attempt had a Lean field projection line-break. Both were fixed
  before the successful kernel-checked CI.

Scope: a focused import-closure Lean build and recursive axiom audit,
not a whole-repository build or a geometric Wentworth determinant theorem.
