# Codex status: Jorgenson degeneration theory

Updated 2026-10-28. Assignment: `CODEX_ASSIGNMENT.md`. All Lean additions are new files under
`RequestProject/Jorgenson/Degeneration/`; the existing collar and consuming theorems are unchanged.

## Checked milestone: local cylinder coordinates and scalar mode energies

Namespace: `ArithCoh.Jorgenson.Degeneration.Cylinder`.

- **`HyperbolicCylinder.lean`** constructs an actual upper-half-plane point
  `exp(ℓθ) (sinh(r)/cosh(r) + i/cosh(r))`, proves its coordinate derivatives and dilation
  equivariance (`deck`), and proves the Poincaré quadratic-form pullback
  `dr² + ℓ² cosh²(r) dθ²` (`poincare_pullback`). The warping factor has core value ℓ,
  is minimized at the core, and satisfies the curvature formula `-f''/f = -1` for ℓ > 0.
- **`CollarFermiBridge.lean`** reuses `ForwardJorgensonCollar`. The actual coordinate change
  `s(r) = -2 arctan(exp r)/a` lands in `(-π/a,0)` for a > 0, has the stated derivative,
  and identifies the existing conformal factor with `a cosh(r)`. The full quadratic-form
  identity `collar_metric_fermi` identifies circumference ℓ = 2πa when θ has period one.
- **`CylinderRadialOperator.lean`** defines the separated scalar differential expression and
  proves its divergence form and exact half-density conjugation using actual first and second
  derivatives (`radial_divergence`, `radial_conjugation`). The resulting potential is
  `V(ℓ,k,r) = 1/4 + (1/4 + (k/ℓ)²)/cosh²(r)`. It is at least 1/4. Half-integral angular
  modes have `k² ≥ π²`, giving the stronger bounds `half_mode_barrier` and `half_mode_window`.
- **`CylinderAngularModes.lean`** constructs actual complex-valued angular exponentials, proves
  their unit norm, first and second derivatives, and unitary deck law. In particular,
  `half_mode_antiperiodic` proves the minus sign under θ ↦ θ+1.
- **`CylinderEnergy.lean`** proves the pointwise and integrated energy identities, with the
  endpoint flux retained. Dirichlet boundary values kill the flux. `dirichlet_energy_ge_quarter`
  proves the 1/4 quadratic-form bound, uniformly in ℓ, k and the finite radial interval.
  `half_mode_dirichlet_energy` gives the explicit stronger bound on [-R,R]:
  `1/4 + (1/4 + (π/ℓ)²)/cosh²(R)` times the conjugated squared L² norm.

These statements are local coordinate and quadratic-form results. No closed/self-adjoint operator,
Fourier completeness, spectrum, heat semigroup, or global Riemannian quotient construction is claimed.
The angular half modes describe a scalar section with anti-periodic holonomy. They have **not** been
identified with the spinor Dolbeault Laplacian on S. In particular, the scalar 1/4 potential bound
must not be cited as a spinor spectral-gap theorem.

## Assignment endpoints still open

| Assigned item | Current status |
|---|---|
| Hyperbolic uniformization and Wolpert, Lemma 3.6 | Local coordinate bridge checked. No global hyperbolic surface construction or metric comparison; `hwolpert` remains open. |
| Spinor heat kernels, §4 | Cylinder coordinate and scalar mode prerequisites checked. Spin connection/Dolbeault identification, kernel construction, parametrix gluing, uniform bounds and pointwise convergence remain open. No `UniformControl` inhabitant is supplied. |
| Jorgenson–Lundelius, Props 3.4, 3.5, 3.8, 3.10 | Cusp geometry, continuous spectrum, relative traces and their degeneration estimates remain open. No inputs of `theorem_3_11` are discharged. |
| Actual degenerating families, Thm 3.13 | No `OneNodeDegeneration` inhabitant is supplied. |

Next analytic step: construct the actual spin connection and separated spinor/Dolbeault operator
on the cylinder. This must establish its relation to the bundle S before using mode estimates in
§4. The scalar expressions here are also available for the scalar relative spectral theory.
No change to the consuming theorem statement shapes is proposed at this stage.

## Verification

The focused run is recorded in `verification/jorgenson-degeneration-cylinder-20261028/receipt.json`.
It freshly recompiles all five new modules and their existing local collar dependency, sequentially,
with Lean 4.28.0 and one compiler thread. Mathlib is pinned to
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` (the repository's v4.28.0 pin), using existing local
Mathlib compiled artifacts. The audit source is `Verification/JorgensonDegenerationCylinderAudit.lean`;
it requests an axiom receipt for every new definition and theorem. The receipt records source/config
hashes, exact commands and exits, the axiom gate, and the repository source-token gate.
