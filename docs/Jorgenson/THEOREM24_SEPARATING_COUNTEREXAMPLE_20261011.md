# Jorgenson Theorem 2.4 — critical source correction (2026-10-11)

Source: supplied 30 May 2019 manuscript, printed pp. 10–12; Propositions 2.1 and 2.2, Theorem 2.4.

## Counterexample: separating genus-two node

Smooth two elliptic curves with period i into a connected genus-two curve, using the separating plumbing of Proposition 2.1. In the component-preserving symplectic basis, Ωτ → diag(i,i), so Im Ωτ → I. At zero characteristic,

θ(0,diag(i,i)) = θ₃(0|i)^2 > 0,

||θ||²(0,diag(i,i)) = θ₃(0|i)^4 ≈ 1.393203929685676859184,

and -log||θ||² → -0.331606080124218688218. These follow from positivity of the Gaussian series, compact-uniform theta convergence on Siegel upper half-space, and continuity of determinant.

Theorem 2.4 as printed nevertheless assigns every node, including a separating one, the term 1/2 log[4π/(-log|τ|²)] → -∞. Therefore its unrestricted all-node statement contradicts Proposition 2.1.

## Correct target and gap

Separating node with nonvanishing limiting theta constant: -log||θ||²(Ωτ) → -log||θ||²(Ω0), with no log-log term.

One nonseparating node with nonvanishing zero-characteristic theta constant: the forward analytic estimates imply

-log||θ||²(Ωτ) = 1/2 log(4π/T) - log||θ||²(B0) + o(1),

provided that the *actual* period of the Riemann-surface family has Fay's asymptotic, where T=-log|τ|². An arbitrary-nodal theorem must determine the independent nonseparating vanishing cycles / rank of the diverging imaginary block, and distinguish theta-null vanishing and characteristic transport. Do NOT simply count all nodes.

## Formalization status

This source audit establishes a mathematical counterexample, not a compiled Lean theorem. Existing forward modules remain uncompiled. The local collar-polynomial proof draft from the previous iteration has not been published to this branch. Remaining genuine geometry: construct globally A-normalized holomorphic differentials on the actual plumbed curve, establish their period asymptotic with justified remainder, and transport spin/theta data. Do not treat Fay's statement as a proved Lean producer merely by adding a hypothesis.
