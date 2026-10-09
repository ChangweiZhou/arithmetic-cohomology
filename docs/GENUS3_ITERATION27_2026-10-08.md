# Iteration XXVII: compact model-norm transport for the double-conic family

## Outcome

Eight new producer modules formalize the useful deductions in the pasted research handoff. Compactness now produces the numerical bounds from positive continuous norm functions, rather than asking for independent numerical bounded-error conclusions. The actual dyadic parameter coset and its characteristic-zero Jacobian exclusion are constructed and proved. The final arithmetic-family theorem is still conditional on geometric comparisons with those norm functions, Hodge residues, stable boundary and Noether data.

A concrete error in the handoff was corrected: at `n=2`, the factorization is

```text
F_2 = (Y² - (X+Z)²) (Y² + (X-Z)²).
```

The second factor has a plus sign. The supplied minus-sign identity is false already at `(X,Y,Z)=(1,0,0)` over the integers. The corrected expression splits into four linear factors after adjoining a square root of minus one. This round proves the identities and counterexample; it does not construct the stable four-line curve or its dual graph.

## Producer interfaces

All names are in `ArithCoh.Parshin.IterationTwentySeven`.

- `CompactNorm.lean`: `compact_abs_bound`, `compact_positive_log_bound`, and `compact_positive_bounds` deduce uniform bounds and a strictly positive lower bound from compactness and actual positive continuous functions. `compact_normalized_order_bound` transports the result through an explicitly supplied equality `order * logp / ramification = -log(norm)`. It does not construct a valuation, extension or stack metric.
- `DyadicCompact.lean`: defines the actual set `3 + 8 Z_2` as the range of an affine map, proves compactness and nonemptiness using mathlib's proved compactness of p-adic integers, and embeds every parameter `N=24k+3`. `dyadic_square_residue` proves `u² = 9 mod 16` by applying the actual p-adic residue ring homomorphism. The four bad factors `u²-2`, `u²-1`, `3u²-2`, `u²+2` are nonzero for every parameter, not only integer samples. `dyadic_model_log_bound` obtains one uniform logarithmic norm bound for the entire progression.
- `DyadicJacobian.lean`: converts those factor exclusions to the nonvanishing of the existing explicit discriminant *candidate*, then reuses the proved complete Ciani critical-support calculation to exclude every nonzero critical point over **any field extension of Q_2**. No identification of the discriminant candidate with the geometric discriminant is needed for that necessary-support exclusion. The result is an actual algebraic Jacobian statement; a projective scheme/moduli morphism is not constructed.
- `QuarticCorrection.lean`: proves the corrected polynomial factorization, its four linear factors after adjoining `i`, the integer counterexample to the supplied formula, and nonvanishing over every nontrivial coefficient ring. `cover_genus_jump` proves the genus-at-least-five / ramified-genus-at-least-six deduction from an explicitly supplied Riemann--Hurwitz equality. It does not construct a cover or prove Riemann--Hurwitz geometrically.
- `EpsilonUpper.lean`: `homogeneous_linear_upper` normalizes any nonnegative edge vector into the actual compact coordinate box `[0,1]^E`; continuity, degree-one homogeneity and zero value at zero yield `|F(l)| <= C sum(l)`. The zero-total-length case is proved separately, so zero-length edges are included. `finite_graph_uniform_upper` gives a common constant for any finite collection. Neither superadditivity nor a conclusion-sized upper-bound premise is required. Actual canonical epsilon, a stable-graph classification, and contraction continuity remain independent inputs. Varying edge sets may be embedded into a common finite edge set, but that embedding is not constructed here.
- `OddBoundary.lean`: for the actual real expression already defined in XXI, proves

  ```text
  |D_odd_expr(N) - 26 log N - (4 log 3 - 3 log 2)| <= 25/N², N >= 3.
  ```

  It proves convergence to that exact constant, and evaluates the expression at `N=3` as `6 log 7 + 8 log 5 + 2 log 11`. The stable arithmetic boundary is not defined to be this expression.
- `CompactFamily.lean`: `compact_model_family_cost` derives one uniform error bound for `W-3D+68 log N` for the actual progression `N=24k+3`. The numerical finite/Hodge/Gram/delta bounds from XXI are **deduced**, using compactness of the dyadic coset and `[0,1/3]`, actual integral Gram scaling and the existing arithmetic remainder theorem. Its geometric hypotheses are listed below.
- `FamilyEpsilon.lean`: `epsilon_family_growth_from_compact` combines the finite-graph homogeneous upper-bound producer, the compact dyadic boundary norm and the already-proved odd-epsilon remainder to deduce a uniform bound on `E-7 log N`. The actual epsilon interpretation and sum-of-lengths/boundary identification are explicit.

## Exact remaining hypotheses of the arithmetic cost theorem

`compact_model_family_cost` has no hypothesis asserting the desired cost bound. It requires:

1. Positive continuous real functions representing the Hodge-frame norm and boundary-section norm on `3+8 Z_2`.
2. A continuous, positive actual integral Gram determinant and a continuous delta function on the real compact parameter interval `[0,1/3]`.
3. The actual residue identity `plane_i(N) = N^-1 frame_i(1/N)`.
4. The actual height comparison, including the finite correction, with those norm and integral Gram functions.
5. The actual stable boundary comparison `D = oddBoundaryExpression(N) - log(boundaryNorm(N))`.
6. Identification of actual Faltings delta with the compact delta function.
7. The actual arithmetic Noether comparison, with the normalization constant retained as a named parameter.

Thus the new gate replaces bare numerical boundedness by more geometric continuity/positivity and comparison inputs. It does **not** discharge those inputs for the Proj family. In particular it does not identify the integral plane frame with the stable frame at two, or prove a stack-level model metric isometry. The theorem provides a useful target interface, not an unconditional arithmetic self-intersection theorem.

For the epsilon theorem, graph-function continuity/homogeneity and finite type indexing, nonnegative actual lengths, their normalized total boundary comparison, and the actual odd-plus-dyadic epsilon split remain explicit premises. No actual graph census, Lear realization or node-thickness identity is inferred from generic compactness.

## Classical-source audit and normalization boundary

The properness of the stable-curve moduli stack and stable reduction are confirmed in the [Stacks Project, Moduli of Curves, Sections 24--25](https://stacks.math.columbia.edu/download/moduli-curves.pdf). Ordinary algebraic/formal model metrics and their relation to continuous non-archimedean metrics are treated in [Gubler--Martin, On Zhang's Semipositive Metrics](https://ems.press/journals/dm/articles/8965617).

These support the proposed route; neither reference, as used here, instantiates the claimed **stack-level** norm-to-stable-lattice or boundary-thickness comparison. Properness alone is insufficient for that identification. A precise realization must specify the family/moduli morphism, the actual line bundles and plane determinant section, compatible pullbacks and descent of their model norms, and the division of extension-field orders by ramification. Different choices of extension degree must produce the same normalized local contribution. The positivity/continuity proofs must apply to these actual norm functions, not arbitrarily defined real proxies.

Likewise, the handoff's plane adjunction/direct-image calculation, stable odd-prime models, completed node standard forms, and weighted-family Hodge realization are not certified merely by reproducing the scalar formulas. Existing coordinate-ring/Petri and polynomial Jacobian results are reused, but the relative dualizing/global section identification remains a geometric producer gap. Arithmetic Noether is retained as an explicit comparison; no classical theorem is simply added as a Lean axiom.

## Verification

The entrypoint is `RequestProject/Parshin/IterationTwentySeven.lean`; the exhaustive origin-based declaration and recursive axiom audit is `IterationTwentySeven/Audit.lean`. The reproducible gate is `python3 scripts/check_genus3_iteration27.py`. Its final focused log and machine-readable receipt accompany this report. Final result: **passed**, with **8 producer modules, 44 exhaustively audited declarations, 23 unchanged local Lean source files, and 3,140 focused Lake jobs**. The recursive axiom set is exactly the three standard axioms, and the forbidden-token scan is empty.

The gate freezes the complete local RequestProject import closure, original source archive, build configuration and compiler/shared wrapper/runtime hashes, scans for forbidden proof shortcuts, and requires unchanged inputs and the kernel audit marker. Only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound` are permitted. No repository-wide build or newly formalized stable-stack theorem is claimed.

The pasted handoff is archived byte-for-byte under `docs/Parshin/sources/iteration-twenty-seven/`, including the incorrect factorization, and checked against `SHA256.json`. The correction is in Lean and this report; the source attachment is not silently rewritten. Unrelated Mumford/analytic WIP and shared build settings are left untouched.

## Research implication

The compactness idea is useful: it removes the need to know exact dyadic correction values **once actual continuous model norms and their normalized geometric comparisons are realized**. It does not presently remove that realization problem. The conditional `-68` family cost and epsilon slope seven remain special-family results and provide no general Parshin/BMY or conductor bound.
