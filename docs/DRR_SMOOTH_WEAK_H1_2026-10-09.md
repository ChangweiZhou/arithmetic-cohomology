# Actual smooth Dolbeault and holomorphic sheaf H1

The original smooth line-valued Dolbeault cokernel is canonically complex-linearly equivalent to the actual weak L2 cokernel. Its finite-dimensionality is now proved, rather than supplied as an input. For a locally rank-one module, this identifies the already constructed intrinsic holomorphic sheaf H1 with the genuine finite-dimensional weak harmonic kernel.

## New mathematical results

- Local weak dbar with smooth right-hand side has a smooth almost-everywhere representative satisfying the literal pointwise dbar equation. The proof uses the constructed Cauchy annulus kernel, mollification, Weyl argument and distribution uniqueness.
- Actual completed partition errors satisfy the exact cancellation identities. Local division by a nonzero partition weight gives regularity of the original coefficient.
- Smooth local representatives of the actual completed line coordinates glue to an original global smooth line section. Overlap compatibility follows from dense smooth approximation and the actual chart-transition null-set transport.
- Every actual weak global primitive of an original smooth form is an original global smooth primitive. This proves injectivity of the canonical smooth-to-weak H1 map; its surjectivity follows from proved finite weak dimension and density.
- The original Dolbeault complex H1 and the intrinsic holomorphic line sheaf H1 are finite-dimensional. Their complex scalar actions and connecting-map comparison are the previously proved ones.
- Actual harmonic one-form coordinates have local smooth representatives. Global smooth harmonic-form reconstruction is a separate ongoing next step.

## Exact endpoints and hypotheses

`complexFibreIntegratedGlobalGraph_smooth_primitive` in `ComplexFibreIntegratedDbarSmoothRegularity.lean` proves actual weak-to-smooth exactness.

`complexFibreOpenSmoothH1WeakEquiv` in `ComplexFibreSmoothWeakH1Equivalence.lean` is induced by the original smooth embedding.

`complexFibreDolbeaultH1WeakEquiv`, `complexFibreLineDolbeaultH1_finiteDimensional`, `complexFibreHolomorphicLineSheafH1_finiteDimensional` and `complexFibreHolomorphicSheafH1HarmonicEquiv` are in `ComplexFibreDolbeaultFiniteH1.lean`.

The geometric inputs are the original projective flat relative curve over a number field, its complex embedding and smooth relative dimension-one generic fibre, the given line-module coefficient system, an actual finite smooth frame partition P, positive smooth area density A, and positive smooth line metric H. The intrinsic holomorphic sheaf comparison additionally assumes `LocallyRankOne L`. No finite-dimensionality, weak regularity, smooth-primitive, compatibility, or cohomology comparison conclusion is postulated.

## Validation and remaining work

Twenty new producers passed focused ordinary Lean 4.28 checks using the existing accepted dependencies. The receipt lists actual terminal exit codes and source identities. No old proof audit or full repository rebuild was performed.

This is the analytic holomorphic sheaf, not algebraic GAGA. Algebraic-to-analytic cohomology bijectivity remains separate. Global smooth harmonic representatives, the resulting actual Hodge/determinant metric comparison, heat/zeta regularization, Quillen normalization and full DRR are not claimed here.

## Canonical branch and Codex integration

Main is canonical under the user's explicit merge/use-main instruction. This checkpoint also merges Codex commit `4cf53e2ff49877ed19380c0faf39a157c19345a5` as a second parent, preserving both histories. Its 116 added Codex files are disjoint from the 56 main-side changed paths since the common ancestor. Their accepted proofs are reused without revalidation. The compact-family norm bounds still require the geometric stable-lattice/model-norm, boundary, Hodge and Noether realization inputs stated in those sources; they do not close Quillen or full DRR.

The synchronized Codex4cf53e2f checkpoint also supplies genuine local diagonal/eigenspace rows, Cartier power frames, signed tensor complexes, a canonical finite norm-square determinant map and localized plane-curve residue. Global product/quotient geometry, geometric Kunneth and determinant descent, the integral boundary correction including primes above2, and Quillen normalization remain explicitly open.
