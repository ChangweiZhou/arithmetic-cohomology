# Actual constrained Dirichlet minimization

This is the first variational producer on the [paper critical path](WENTWORTH_PAPER_CRITICAL_PATH_2026-10-11.md): the original exterior boundary problem required for [Wentworth 2008, Proposition 3.5, pp. 343–344](https://math.umd.edu/~raw/papers/bose.pdf), then Corollary 3.6, Proposition 5.1 and Theorem 1.3.

## Genuine geometric objects

`G` is the closure of the original smooth scalar differential graph, represented through the actual canonical unit line and its integrated Hermitian completions. `D` is its original completed Dolbeault differential. The scalar input is identified with the actual area-measure L2 space by the previously proved surjective unit-line isometry.

For the physical coordinate disk `B = chart.symm '' ball(0, exp(a))`, the variation space `V` is the kernel of actual L2 restriction to B. Membership is proved equivalent to actual a.e. vanishing on B. It is a closed subspace. The compact inclusion and proved global graph estimate imply that `D(V)` is closed; no supplied coercivity, Poincaré constant or exterior solution is assumed.

## Accepted conclusions

For every `f : G`, the construction produces `u : G` satisfying:

- `u - f ∈ V`, hence the same actual scalar values a.e. on B;
- `inner(D u, D w) = 0` for every original variation `w ∈ V`;
- `norm(D u) ≤ norm(D f)`;
- `norm(D u) ≤ norm(D g)` for every competing `g` with `g - f ∈ V`.

The specialization to every original globally smooth scalar is proved. Projection is only used after deriving closedness of the actual differential range.

The original compact chart-test lift, recovered as a scalar through the canonical-unit equivalence, vanishes outside its actual physical compact support. Therefore the original partition-cutoff lift of every plane test supported away from B is an admissible member of V. This is the geometric test adapter required for the next exterior-local Euler equation.

## Exact checked scope

Six new Lean sources: variation, minimizer and test-support producers, with their three audits. Six focused successful checks yielded fourteen reports using only `propext`, `Classical.choice` and `Quot.sound`. The exact source union has 202 files; the other 196 are unchanged sources already published on the Wentworth branch. The receipt records hashes and source-matched logs. Checks used one thread, 6500 MB, 180 seconds per source and default heartbeat limits. No hosted CI was requested.

## Remaining indispensable steps

The literal exterior-local weak equation, interior regularity, construction of smooth real harmonic exterior representatives, and radial trace approximation remain separate consumers. The real trace range must first be dense in the genuine real-valued circle L2 space, then complexified. The bounded restriction is the inverse direction `E⁻¹`; the inward continuation `E` has a proper domain. This checkpoint proves neither full-L2 boundary solvability nor Proposition 3.5, Corollary 3.6 or bosonization.
