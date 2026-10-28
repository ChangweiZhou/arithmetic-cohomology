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

## D1 topology substep: constructed compact Hausdorff plumbing fibers

The shared carrier is now `Plumbing.Fiber B τ`, defined once in `PlumbingFamily.lean`.
This is a quotient constructed from fixed base coordinate data, not a varying surface supplied as
an input. `Plumbing.BaseCharts X` specifies two disjoint open partial homeomorphisms to ℂ whose
targets contain the closed unit disk. Parameters satisfy `0 < ‖τ‖ < 1/16`.

- **`PlumbingGluing.lean`** constructs two-piece open gluing from an explicit equivalence relation.
  Both pieces embed openly and injectively and cover the quotient. A closed overlap graph implies
  Hausdorffness; this implication is proved by separating points with open neighborhoods.
- **`PlumbingFamily.lean`** removes the two closed disks of radius 1/4 from the fixed base and glues
  in the neck `‖τ‖ < ‖z‖ < 1`, with branch maps `z₁ = z`, `z₂ = τ/z`. The two branch sources and
  targets are proved disjoint. The overlap graph is the union of the graphs of the two continuous
  inverse branches, so the quotient fibers are Hausdorff. `exteriorInclusion` and `neckInclusion`
  are actual open embeddings. `overlap_graph` records their precise coordinate identifications.
- **`PlumbingCompactness.lean`** proves compactness for a compact base. A fixed closed core obtained
  by removing the two open disks of radius 1/2, together with the closed neck subannulus
  `2‖τ‖ ≤ ‖z‖ ≤ 1/2`, covers each quotient (`compact_core_cover`). Both pieces are compact, and
  their images prove `fiberCompact`. Compactness is not an input about the fibers.
- **`PlumbingCharts.lean`** constructs `fiberChartedSpace : ChartedSpace ℂ (Fiber B τ)` from the
  restricted base charts and the neck coordinate. For a compact base the fibers are second
  countable (`fiberSecondCountable`). Thus, given a fixed compact Hausdorff topological surface
  with the marked charts, these are actual compact Hausdorff topological surfaces.

This is **not completion of D1**. Holomorphic compatibility of the fiber atlas (`IsManifold` over ℂ),
connectedness/genus, and a holomorphic total family extending to the nodal central fiber have not been
proved. No grafted metric, core-geodesic theorem, or exact core-length theorem on this quotient is
claimed. The existing local collar results still do not discharge `hwolpert` for this family.

## Assignment endpoints still open

| Milestone | Current status |
|---|---|
| D1: plumbing and metric hyperbolic near the node | Compact Hausdorff quotient fibers and topological atlas checked. Holomorphic compatibility, smooth positive metric grafting, exact central-collar agreement, and the core geodesic/length remain open. No global uniformization is needed for the assigned grafted-metric route. |
| D1b: Fay Prop 2.2 | Shared nonzero-parameter fiber carrier is defined. Normalized differentials, periods and `OneNodePeriods` remain open. |
| D2: spinor operator | Scalar cylinder and anti-periodic mode prerequisites checked in the first milestone; spin connection and Dolbeault identification remain open. |
| D3–D4: heat kernels and gluing | Kernel construction, uniform bounds and pointwise convergence remain open. No `UniformControl` inhabitant is supplied. |
| D5: Jorgenson–Lundelius | Cusp geometry, continuous spectrum, relative traces and degeneration estimates remain open. No inputs of `theorem_3_11` are discharged. |
| D6: assembly | No `OneNodeDegeneration` inhabitant is supplied. |

Next D1 steps: establish holomorphic compatibility of the glued atlas from compatible fixed base
charts, then construct the smooth grafted metric with exact agreement on a central subcollar and
prove the core-geodesic/length statement. The complete collar density is singular at the annular
ends, so the graft must transition to the fixed base metric there; exact agreement on the central
subcollar is the needed property. D1b must use the same `Plumbing.Fiber` carrier.
No change to the consuming theorem statement shapes is proposed at this stage.

## Verification

The focused run is recorded in `verification/jorgenson-degeneration-cylinder-20261028/receipt.json`.
It freshly recompiles all five new modules and their existing local collar dependency, sequentially,
with Lean 4.28.0 and one compiler thread. Mathlib is pinned to
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` (the repository's v4.28.0 pin), using existing local
Mathlib compiled artifacts. The audit source is `Verification/JorgensonDegenerationCylinderAudit.lean`;
it requests an axiom receipt for every new definition and theorem. The receipt records source/config
hashes, exact commands and exits, the axiom gate, and the repository source-token gate.

The D1 topology substep has its own focused run in
`verification/jorgenson-degeneration-plumbing-topology-20261028/receipt.json` and audit source
`Verification/JorgensonDegenerationPlumbingAudit.lean`. All four new project modules are freshly
compiled sequentially. The audit enumerates their explicit definitions, theorems, structures,
structure constructors and named instances. Fixed-base hypotheses and all remaining analytic
obligations are recorded in that receipt. Generated projections/recursors are not enumerated
separately.
