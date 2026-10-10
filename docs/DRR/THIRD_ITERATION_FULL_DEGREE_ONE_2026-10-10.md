# DRR iteration 3: original full degree-one spectral basis

**Integrated verification update (2026-10-10):** These sources now pass the full Lean 4.28.0 build and originating-declaration kernel/axiom audit on local main. Receipts are in `verification/main-integration-20261010-round2/`. Draft-status statements below describe the branch handoff before integration; geometric heat-semigroup, operator-trace and Quillen comparison limitations remain.

**Date:** 2026-10-10  
**Branch:** `codex/drr-spectral-determinant-line-bridge-20261010`  
**Base main:** `3bb71859cf82a801c7d6595b9e25213f6393621e`  
**New proof status:** **DRAFT — NOT COMPILED OR AXIOM-AUDITED.**

## 0. Critical correction to the previous iteration

The previous discussion wrongly treated finite-dimensional weak harmonic H¹ as
an open research obligation. **It was already proved and focused-compiled on
2026-10-09.** See

- `RequestProject/Archimedean/ComplexFibreIntegratedAdjointCompact.lean`;
- `RequestProject/Archimedean/ComplexFibreIntegratedFiniteWeakH1.lean`;
- `docs/DRR_ACTUAL_ADJOINT_FINITE_H1_2026-10-09.md`;
- `docs/DRR_ACTUAL_ADJOINT_FINITE_H1_2026-10-09.verification.json`.

The accepted endpoint
`complexFibreIntegratedHarmonicOne_finiteDimensional` uses geometric compact
Rellich embedding of the *genuine adjoint graph*, the exact graph norm, and
the finite-dimensionality theorem for a compact isometric embedding. The
accepted endpoint `complexFibreIntegratedWeakL2H1_finiteDimensional`
identifies the actual finite weak quotient, and
`complexFibreIntegratedDbarOperator_finiteDimensional_cokernel`
also holds. All are **weak L² / unbounded Hilbert operator** claims, not
algebraic GAGA or smooth/sheaf H¹ identification.

The previously introduced duplicate `ComplexFibreIntegratedHarmonicOneFinite.lean`
has therefore been **deleted** from the draft branch. Its short-lived
commit remains visible in Git history, but it is not in the final tree.

The abstract counterexample from iteration 2 remains valid: *degree-zero
compact resolvent alone* does not force finite harmonic H¹. This project
has the **additional independent adjoint graph compactness**, which closes
that gap. Never present finite weak H¹ as an unproved premise again.

## 1. Genuine remaining operator comparison

Let T be the actual closed densely defined Dolbeault operator on the
smooth complex fibre in the project's integrated L² completions.
Write E for degree-zero coefficients, F for degree-one forms, and
Q=range(T). The accepted original closed-range theorem gives
F=Q ⊕ Q^orth, and the accepted finite-weak-H¹ theorem gives
dim_C(Q^orth)<∞.

The preceding PR producers (still uncompiled!) aim to establish:
- actual compact resolvent eigenbasis `v_i` in E is the **accepted** input;
- `D(S v_i)=mu_i T v_i` and dense span of `T v_i` in Q;
- `lambda_i=Re(mu_i)^(-1)-1 > 0` for nonfixed `mu_i != 1`;
- `<T v_i,T v_j>=lambda_i delta_ij`, so
  `u_i=T v_i/sqrt(lambda_i)` is an orthonormal basis of Q;
- `u_i` is a genuine domain-sensitive eigenvector of T T* with
  eigenvalue lambda_i.

Iteration 3 then combines these with **already finite** Q^orth.

### A. Exact zero-eigenspace identification

`ComplexFibreIntegratedOneZeroEigenspace.lean` proposes:

```lean
complexFibreIntegratedWeakOneLaplacianEigenspace_zero_eq_orthogonal
complexFibreIntegratedWeakOneLaplacianEigenspace_zero_finiteDimensional
```

Here E1(0) is the previously defined literal partial-operator composition
eigenspace of T T*, with the adjoint's and T's domains both explicit.

Mathematical proof: If y is a zero eigenvector, then the genuine formal
adjointness identity gives
`||T*y||²=<T*y,T*y>=<y,TT*y>=0`, so T*y=0. Therefore
y∈range(T)^orth. Conversely the previously constructed harmonic
adjoint-graph element `(y,0)` for each y∈range(T)^orth gives all
required domain memberships and TT*y=0. Hence E1(0)=Q^orth.
No kernel-to-cohomology assumption is added.

### B. Full degree-one Hilbert basis

`ComplexFibreIntegratedFullOneHilbertBasis.lean` proposes:

```lean
complexFibreIntegratedFullOneVector_orthonormal
complexFibreIntegratedFullOneVector_range_le_span_closure
complexFibreIntegratedFullOneVector_harmonic_le_span
complexFibreIntegratedFullOneVector_span_closure
complexFibreIntegratedFullOneHilbertBasis
```

The index is the actual disjoint union

```text
{ i : resolvent index // mu_i != 1 }  ⊕  Fin(dim_C(Q^orth)).
```

The first component uses the preceding actual positive-range Hilbert
basis; the second is the standard finite orthonormal basis of the
accepted finite harmonic orthogonal complement. Mixed inner products
vanish by orthogonality of Q and Q^orth. The two range-span proofs and
the original orthogonal decomposition produce density in F.
`HilbertBasis.mk` then constructs the genuine full Hilbert basis;
no extra completeness hypothesis is added.

### C. Actual full-spectrum eigen-equations

`ComplexFibreIntegratedFullOneSpectrum.lean` proposes:

```lean
complexFibreIntegratedFullOneEigenvalue
complexFibreIntegratedFullOneHilbertBasis_mem_originalEigenspace
```

The spectral value is lambda_i on positive indices and exactly zero on
harmonic indices. The original domain-sensitive E1 predicate is proved
for each index: the first component by the previously built actual
nonzero `T T*` eigenvector map, the second by the new E1(0)=Q^orth.
This is a claim about the ORIGINAL unbounded operator, not about an
auxiliary diagonal replacement.

**If the complete Lean chain passes,** it yields a genuine complete
pure-point spectral eigenbasis in degree one, with finite multiplicity
of zero and positive spectrum matching the accepted degree-zero
resolvent spectrum.

## 2. What this does *not* prove

- The full degree-one heat semigroup is not constructed or identified
  with the diagonal operator `e^{-t lambda}`; a functional-calculus
  or semigroup uniqueness argument is still required.
- The *positive* scalar heat and Dirichlet series reindexing from
  iteration 2 is not a stand-in for degree-one geometric heat trace.
- Harmonic **weak L²** finite dimensionality is checked, but the
  smooth Dolbeault/sheaf comparison and the algebraic/analytic GAGA
  map are **not** bijections proved by this step.
- No integral S6 determinant lattice/coherent comparison, normalized
  Quillen torsion metric or Bott–Chern variation is inferred.
- Relative horizontal DRR is already checked. Full DRR still
  separately requires generic and integral global Mumford isomorphism
  `lambda(O)^12 ≅ <omega,omega>⊗O(Delta)`, including normalizing units,
  thickness/discriminant orders, and canonical coherence.

## 3. Exact proof-verification gate

The source branch contains an updated

```text
RequestProject/Archimedean/ComplexFibreIntegratedPositiveOneAudit.lean
```

and a reproducible collector:

```sh
python3 scripts/check_drr_positive_one.py
```

The collector invokes the pinned Lake audit target, saves source/config
SHA-256 identities and compiler output, and leaves the logical-dependency
review explicitly separate.

Verification must compile ALL new producer files in dependency order and
check the endpoint proofs' dependency sets. Only
`propext`, `Classical.choice`, and `Quot.sound` or subsets are allowed.
A fresh complete focused receipt is required; historical accepted
adjoint/H¹ receipts cannot be relabeled as validation of this new
full-basis chain.

**No Lean executable, Mathlib cache, GitHub Actions success, or compiler
receipt is available in the current authoring runtime.** Therefore
neither iteration 2 nor iteration 3 newly drafted Lean code is yet
kernel-checked, and the PR remains draft/unmerged.

## 4. Immediate next mathematical task

First repair and compile the new positive basis, Gram, normalized range
basis, exact E1(0), and complete eigenbasis.

Then construct the actual degree-one heat semigroup for the closed
unbounded `T T*`, or apply an existing proved spectral functional calculus
to its complete eigenbasis. Show its trace equals

```text
Tr(exp(-t T T*)) = dim_C ker(T*) + Σ_{lambda_i>0} exp(-t lambda_i).
```

The right-hand positive series is already constructed and summable in
degree zero; the harmonic contribution is now known finite. This
gives a non-circular target for degree-one zeta/determinant comparison,
before the independent geometric Quillen and GAGA identifications.
