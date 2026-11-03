# Wentworth §3 forward iteration — closed range of the actual real exterior DtN shift

Date: 2026-10-11. Base: `codex/wentworth-branch@ff2264c6f792c333a3da22c2a551b530793fe283`.

## Precise new result and dependency

The branch has constructed the genuine original-geometric real exterior Dirichlet-to-Neumann partial operator `T₀`, its dense real Haar-L² domain, mixed Green symmetry, positivity and closability. It has supplied the minimal closed graph `T := T₀.closure` and proves `T` remains positive and symmetric. The existing `ComplexFibreGeometricExteriorDtNShiftCoercive.lean` proves `‖u‖ ≤ ‖u+Tu‖`; alone this **does not** give a closed range unless one also controls `Tu`.

For every graph pair `(u, Tu)` positivity gives

    ‖u+Tu‖² = ‖u‖² + 2⟨u,Tu⟩ + ‖Tu‖² ≥ ‖u‖² + ‖Tu‖².

The graph is a closed linear subspace `G ⊆ H_R × H_R`, hence complete in the product norm `‖(x,y)‖=max(‖x‖,‖y‖)`. Define the genuine graph-sum bounded linear map

    S : G → H_R,      S(u,Tu) := u+Tu.

Then `‖p‖_G ≤ ‖S(p)‖` for all `p∈G`; by applying this to differences, `S` is 1-antilipschitz. Mathlib's `ContinuousLinearMap.closed_range_of_antilipschitz` gives the unconditional **closed range** assertion

    closure Ran(I + T) = Ran(I + T).

No assumed inverse or coercivity of an unrelated Fourier model enters this proof.

The new small-import proof candidate is `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNShiftRange.lean`, accompanied by `...ShiftRangeAudit.lean`. It also derives the *conditional* criterion

    Dense Ran(I+T)  →  Ran(I+T)=H_R.

The source uses the original geometric closed-graph Green pairing and its prior Lean producers; the generic Hilbert-graph lemma is merely an internal, reusable functional-analytic step.

## Critical path after this slice

1. **Certification gate:** the entire geometric original-operator prerequisite chain is still `[skip ci]`. Focused import-closure compilation and recursive `#print axioms` are required to call this new source candidate a verified Lean proof. In particular, the earlier chart-test-decomposition publication hold must be cleared; don't infer verification from source existence.
2. **Exact remaining PDE gate:** show `Dense (Ran(I+T))`, equivalently no nonzero `H_R` vector annihilates `⟨u+Tu,w⟩` for every original geometric graph input. A constructive solution of the ORIGINAL exterior Robin minimization (`∂ν u+u=f` at the circle), or the correct closed energy-form/Friedrichs realization plus a proven operator-core identification, would discharge it. The pre-existing *Dirichlet* minimizer is **not** a Robin solver and cannot be substituted silently.
3. Prove that the resulting geometric self-adjoint realization has the precise Sobolev/Fourier trace domain and differs from the annular `|n|` multiplier by the required smoothing/trace-class remainder. The accepted one-sided lp² `transferCLM` alone does not prove a geometric DtN comparison.
4. Complete Wentworth's geometric jump determinant/Corollary 3.6, BFK gluing, disk determinants and metric anomaly formulas; then Proposition 5.1 degeneration and the genus-one pinning of the `c_g` bosonization coefficient. No part of this final chain is claimed completed by the shifted-range result.

## Verification receipt

This is **authored source-level Lean**, not a pinned `lake` build: there is no Lean toolchain in the current runtime; Actions runner availability is limited. The `#print axioms` statements are prepared but have not executed. Commit metadata uses `[skip ci]` specifically to avoid draining Actions budget on an unverified or broad build.
