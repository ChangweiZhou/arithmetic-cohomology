# Six-parameter K4 moduli-chart iteration

Source: `sources/moduli-chart/k4_moduli_chart_iteration.tex`, with the supplied
`verify_k4_moduli_chart.py` preserved verbatim. These files are mathematical
source material. The Python script is not a Lean proof or an axiom source.

This round follows the agreed strategy: standard geometric and analytic
inputs remain explicit; deductions are proved in Lean. It extends the previous
pencil and atlas modules without replacing their weaker results. The atlas and
all-prime commits were pushed first, through `5dfc441`, on
`codex/parshin-ramification`. This moduli-chart round is a separate commit on the same branch, pushed after
its build and audit.

## Checked deductions

| Module | Contents |
| --- | --- |
| `Algebra` | Actual multivariate quartic and its six perturbations; node evaluations; vanishing off-diagonal first jets; retained nodes; Euler and radial Hessian identities; ordinary-node witness and determinant −45; complete coefficient expansion; central Hessian determinant zero and a minor −1 at each node. |
| `Arithmetic` | Integral recovery from the seven selected coefficients; common divisors of coefficients and parameters; recovery and injectivity over any commutative ring; positive common-value gcd, exact valuation via powers dividing every value, congruence stability of exact orders, and equality from prime valuations. |
| `GeometryChecks` | Coefficient-minor action and integral inverse; actual quotient-rule Jacobians on the torus and one-line stratum; nonzero Jacobians; actual first-jet matrix and nonzero minor at (1,1); three line-system symmetries and their perturbation permutations. |
| `Dimension` | Properness from a witness followed by the standard dimension loss for a proper closed subset of an irreducible incidence variety; finite-piece/image dimension budget ≤4; nondegenerate witnesses for the off-node and fixed-node pieces. |
| `Frames` | Conservation implies exact factorization of a six-row period matrix through the K4 cycle matrix; the bottom block at the central point is the identity. |
| `Comparison` | Finite horizontal coefficient control and vertical fiber costs; coefficient effectivity gives both Cartier inequalities; positive trait pullback gives the local bound; ramification/residue-degree normalization gives the all-prime bound `abs(Δ − log abs D) ≤ c log g + C`; lower finite mass. |
| `Estimates` | Independent-width cubic scaling and monotonicity; determinant lower bound `(2π)^3 Ψ(T)/16`; same-frame height bound; exact signed arithmetic closing; plain and bounded-gcd estimates; compact coefficient 1/3; proximity budget and a uniform radius for bounded collar errors. |
| `Discriminant` | Logarithmic expansion from the degree-21 residual factor and the six coordinate factors; compact-chart degree-27 mass; uniform height constant from continuity and strict positivity of the actual Gram determinant on a compact space. |
| `Sieve` | Positive density from finite-prime densities, a positive limiting local product, and normalized tail estimates; finite-set count inequality; contradiction with proper-locus counts tending to zero; density of the counted set; transfer under a continuous dominant map; scaled-box ratio bounds. |
| `Results` | Main signed inequality assembled from the frame/collar, boundary, discriminant, and Noether inputs; removal of signed terms using the genus-three Wilms bound. |

The existing K4 proof supplies the actual residue frame, its determinant −1,
all maximal minors, the sixteen-term polynomial Ψ, and determinant monotonicity.
The new multiscale estimate retains Ψ(T); it assumes neither equal widths nor
comparability of their growth rates.

The signed conclusion is

```
e ≤ (5/7)Δ − δ − (12/7)Σ log|a_e| − 6 log Ψ(T) − 12J
    + (12c/7)log g + (12/7)C_D − 6 log(2π) + 12 log 4.
```

Wilms and nonnegativity give the plain `5/7` inequality with the gcd cost.
A bounded gcd absorbs that cost into a constant. On a compact smooth subchart,
the finite mass is `27H + O(1)` and the uniform height bound is `3H + O(1)`;
Noether then gives the separate `1/3` inequality. The density argument is about
coefficient vectors in expanding boxes, not a counting measure on curve
isomorphism classes.

## Explicit standard interfaces and remaining foundations

The repository still does not construct arithmetic surfaces, stable moduli
stacks, plumbing charts, or the full restricted discriminant. In particular,
passing Lake does not establish their geometric realization. The interfaces
used in this round are:

- Stable deformation theory and the implicit/Morse theorem with parameters:
  smoothing coordinates are coordinate parameters times nonvanishing units;
  the six independent node evaluations give the local moduli chart. The stack
  étaleness assertion is not a constructed morphism in Lean.
- Incidence-bundle, irreducibility, proper-image and closed-subset dimension
  theory. `Dimension` proves the numerical dimension deduction from these
  rules and properness witnesses; it does not build the incidence scheme.
  Properness is required for a **closed** subset, not an arbitrary subset.
- The nodal description and homogeneity of the degree-27 plane discriminant:
  its restriction factors as the six coordinates times a degree-21 residual
  with nonzero central value. The actual residual polynomial and homogeneous
  bad-ideal generators are not expanded in either the manuscript or Lean.
- One proper normal comparison model, its exceptional ideal divisor and
  boundary discrepancy; coefficient effectivity on a normal model; positive
  trait pullback; the exceptional order equals ramification times the local
  gcd valuation. The ensuing divisor, trait and normalized inequalities are
  deductions, not new axioms or an assumed global comparison estimate.
- Proper-duality lattice inclusion and the exact same-frame height identity;
  holomorphic conserved periods, uniformly bounded collar errors, and the
  positive-semidefinite collar restriction remainder. Matrix algebra and
  determinant/height deductions are proved. Uniform analytic plumbing and
  actual Hodge integrals are not constructed.
- Numerical arithmetic Noether, the Wilms genus-three lower bound, and the
  continuity/positivity of the actual Gram determinant on the compact subchart.
- CRT finite-prime counting, a positive limiting local product, the normalized
  codimension-two geometric-sieve tail, and proper-cone lattice estimates.
  Positive all-prime density and the density consequence are proved from those
  inputs; they are not assumed conclusions. The number-theoretic local
  conditions must be connected to the actual bad-ideal evaluations when the
  geometric generators are constructed.

Every hypothesis remains visible in the theorem signatures. There is no
`sorry`, admission, custom axiom, or native decision oracle. The primitive
results remain independently available before the stronger compositions.

For zero generator values, Lean's `padicValInt` defaults to zero. Consequently
`valueGcd_valuation` uses the correct divisibility characterization, rather
than taking a minimum of default valuations including zero values. This
preserves the manuscript's usual valuation convention `v_p(0)=∞`.

## Reproduction

Run `lake build` from the repository root. `ModuliChart/Audit.lean` lists every
new theorem, including the small Fin-index normalization helpers. The build
prints axiom dependencies; `scripts/check_axioms.py` checks the extracted
receipt log against the audit source. `scripts/check_source.py` separately
scans all project Lean sources for forbidden proof shortcuts.

Source hashes, proof hashes, build status and gate receipts are recorded in
`moduli-chart-validation.json` and `moduli-chart-axioms.log` beside this file.
