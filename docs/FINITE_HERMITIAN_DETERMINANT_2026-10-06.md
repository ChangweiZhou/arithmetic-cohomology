# Finite Hermitian determinant transport: completed bounded tranche

2026-10-06 UTC. Branch: `iteration-11-sparkie-internal-dolbeault-determinant`.
Base: checked S6 commit `e1af08190c8834e0d0b8c28a7532f9c060ae628b`.
Previous finite checkpoint: `24588875041af4a97e576ebbfdd1fc0dda568f35`.

The finite two-term construction, its actual determinant maps, harmonic and
full-cokernel targets, and the stated finite block norm formulas are checked.
All **19 current modules** have successful guarded focused checks; **87 named
axiom closures** use only `propext`, `Classical.choice`, and `Quot.sound`.
An independent read-only review found no blocking semantic defect and matched
the exact sources, inputs, artifacts, receipts, logs and guards. No
full-repository build was run. The analytic and arithmetic comparison
boundaries below remain open.

This report updates the status of the finite obligations in the earlier
[acyclic checkpoint report](FINITE_HERMITIAN_ACYCLIC_2026-10-06.md), which is
retained unchanged as a historical record.

## 1. Actual lines, cochain metrics, and acyclic contraction

For finite-dimensional complex Hermitian cochain spaces with `dimℂ V=n` and
`dimℂ W=m` (witnessed by the bases in the declarations), the line is

    DetLine n m V W = (⋀[ℂ]^n V) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^m W).

`detCoordinate` and `detLineCoordinate` are actual linear equivalences with
explicit inverses, constructed from alternating maps and exterior powers.
`detLineNorm e f` is the ordinary complex norm of the determinant coordinate
for orthonormal cochain bases `e,f`. Nonnegativity, zero detection, triangle
inequality, scalar homogeneity, the pure-tensor formula, and independence of
the orthonormal bases are proved. No acyclic correction occurs in this metric.

For an actual invertible differential `d : V ≃ₗ[ℂ] W`, the contraction is

    acyclicContraction d (x ⊗ φ) = φ (exteriorPower.map n d x).

Its invertibility is proved, giving `acyclicTrivialization`. Its underlying
map is independent of all auxiliary bases. `differentialDeterminant b c d`
is computed from `d`; it is not an input scalar. `transportedAcyclicNorm`
evaluates the cochain metric on the inverse image under this equivalence.

For orthonormal rank-one bases and `d (e 0) = s • f 0`, the actual generator
maps to `s`, its inverse image of `1` is `s⁻¹ • (e ⊗ f⁻¹)`, and

    transportedAcyclicNorm e f d 1 = ‖s‖⁻¹.

The nonvanishing follows from invertibility. Checked regressions include
`s=1`, `s=2`, every unit complex phase, `s=i`, and the actual two-block
differential with entries `2,3` (determinant `6`, transported norm `1/6`).

## 2. Coordinate changes and successive elimination are actual maps

`detLineMap e0 e1` uses the exterior map in degree zero and the inverse-dual
exterior map in degree one. Identity, composition, inverse, generator and
coordinate formulas are proved. It preserves the determinant norm when the
degreewise maps are **linear isometries**.

For acyclic differentials, `acyclicContraction_detLineMap` and
`acyclicTrivialization_detLineMap` require the genuine cochain square

    e1.toLinearMap.comp d.toLinearMap = d'.toLinearMap.comp e0.toLinearMap.

Under that hypothesis they prove commutativity of the actual contraction and
trivialization maps. `transportedAcyclicNorm_isometric_naturality` adds
degreewise isometry hypotheses. Metric invariance under arbitrary
quasi-isomorphisms is not asserted.

`detExteriorSum` and `detLineSum` factor ordered direct sums and are independent
of all input bases. For actual invertible differentials `d,e`,
`acyclicContraction_orderedSum` and `acyclicTrivialization_orderedSum` identify
the contraction of `d.prodCongr e` with tensor contraction after this line map.

The precise successive-elimination statements are
`acyclicElimination_left_first`, `acyclicElimination_right_first`, and
`acyclicElimination_order_independent`. Each is an equality of actual linear
maps: apply `detLineSum`, eliminate one factor by its actual contraction, and
then contract the retained factor. Both two-block orders equal the direct
contraction of `d.prodCongr e`. These statements concern the displayed finite
two-block maps, not an unconstructed general determinant category.

## 3. Harmonic reduction and the full cohomology line

For any actual linear map `d : V →ₗ[ℂ] W` between finite-dimensional complex
Hermitian spaces, the construction defines

    H0 = ker d,       A = (ker d)⊥,
    B  = range d,     H1 = (range d)⊥.

It proves the orthogonal cochain decompositions and that the actual restriction
`dA : A ≃ₗ[ℂ] B` is invertible. The harmonic projections and contracting
homotopy satisfy `h d + P0 = id` and `d h + P1 = id`. Neither the decomposition
nor the acyclic restriction is an assumed field.

For bases of dimensions `p=dim H0`, `q=dim H1`, and `r=dim A=dim B`,
`harmonicDeterminantEquiv` is the actual composite of cochain determinant
transport, ordered factorization, contraction of `dA`, and the tensor unitor.
It is independent of all four auxiliary bases.

`cokernelHarmonicEquiv` constructs the harmonic representative of the **full
quotient** `W ⧸ range d`, with inverse the actual quotient class map.
`norm_cokernelHarmonicEquiv` proves preservation of the standard quotient norm;
`cokernelHarmonicIsometry` bundles that proved isometry.

`cohomologyToHarmonicDeterminant` is its actual determinant map, and
`cohomologyDeterminantEquiv` therefore has the target

    DetLine p q (ker d) (W ⧸ range d).

The determinant-level quotient/harmonic square commutes as actual maps.
`cohomologyDeterminantNorm` uses the proved quotient/harmonic isometry and the
harmonic metric; its definition contains no acyclic scalar. For arbitrary
orthonormal cochain coordinates, `cohomologyDeterminantEquiv_inverse_norm`
derives

    ‖transport⁻¹(y)‖cochain = ‖det(dA)‖⁻¹ · ‖y‖cohomology.

### Ordering and sign boundary

These constructions use **ordinary ordered tensor products**. The harmonic
assembly orders degree zero as `H0 ⊕ A` and degree one as `H1 ⊕ B`.
The original orthogonal target decomposition is `B ⊕ H1`; its actual swap
to harmonic-first order is included in the map. Comparing the exterior
generators in these two degree-one orders contributes **`(-1)^(r*q)`**, where
`r=dim B` and `q=dim H1` (in particular, minus when both dimensions are one).
The norm is insensitive to this unit sign. No separate Lean theorem comparing
these ordinary maps with a graded/Koszul convention or the S6 determinant
transport is claimed. That comparison is a later obligation, not a suppressed
sign or an already established S6 metric theorem.

## 4. Finite spectral blocks, cutoffs, multiplicities, and weights

For an actual invertible differential `d : V ≃ₗ[ℂ] W` with the explicitly supplied orthonormal basis
action `d(e_i)=s_i f_i`, `differentialDeterminant_of_basis_action` computes its
determinant by alternating multilinearity. Thus

    norm of transported 1 = (∏ i, ‖s_i‖)⁻¹.

For positive real `lam i` and the supplied action
`d(e_i)=sqrt(lam i) f_i`, the separately proved formulas are

    norm of transported 1         = ∏ i, (sqrt(lam i))⁻¹,
    squared norm of transported 1 = ∏ i, (lam i)⁻¹.

Each index denotes one **complex** basis vector; repeated entries are counted
with their complex multiplicities. The basis-action hypothesis describes the
actual differential, not its determinant or the desired norm conclusion.
Existence of such a spectral basis for an arbitrary differential is not proved
here. `OrthogonalBlocks` also constructs the actual diagonal differentials,
rather than only deriving identities between numerical lists.

`FiniteSpectralCutoff` selects precisely the finite subtype
`{j : Fin n // 0 < lam j ∧ lam j ≤ R}`. It constructs the cutoff differential,
computes its determinant and both norm formulas, and constructs zero extension
into the full finite coordinate space. The inclusion is proved injective,
norm-preserving, and compatible with the actual full differential;
`spectralCutoffIsometry` bundles exactly this inclusion. The full square-root
diagonal map can be noninvertible; its nonpositive entries give zero.
This is a finite construction on supplied diagonal data, not a spectral cutoff
of a constructed geometric Dolbeault operator.

For a finite label type `σ` and natural weights `w σ`, the actual repeated
complex space is indexed by

    Σ σ, Fin (w σ) × Fin (n σ).

Its dimension is `∑ σ, w σ * n σ`. The weighted differential, determinant,
norm and squared norm are proved for these distinct copies. In particular,

    norm = ∏ σ, ((∏ j, sqrt(lam σ j))⁻¹)^(w σ),
    squared norm = (∏ σ, (∏ j, lam σ j)^(w σ))⁻¹.

Labels may be used for embeddings only after specifying that interpretation.
These theorems do not identify repeated complex copies with conjugation-fixed
arithmetic fibres, and do not turn Hermitian norms into real Gaussian-volume
factors.

## 5. Exact verification record

Lean 4.28.0 and Mathlib commit
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` were reused unchanged.
The [complete manifest](../verification/FINITE_HERMITIAN_COMPLETE_2026-10-06.json)
records all 19 successful source/recursive-input/artifact/receipt/log/guard
tuples and the 87 named closures. Its SHA256 is
`98f4b4e598826bdeddf8766026183e8f1be29968edaa88947f725d1ec97e3f28`.

There are 13 implementation modules: `DeterminantLine`, `AcyclicTransport`,
`ScalarRegressions`, `OrthogonalBlocks`, `HarmonicDecomposition`,
`DeterminantSum`, `DeterminantMap`, `HarmonicDeterminant`,
`HarmonicCohomology`, `AcyclicNaturality`, `FiniteSpectralCutoff`,
`SpectralBasisTransport`, and `CohomologyDeterminant`.

The six successful audit outputs record exact declaration types, all their
hypotheses, and named axiom closures for the completed substeps:

- [FiniteAcyclicAudit: 15 closures](../verification/focused-runs/FiniteAcyclicAudit-20261006T000033.log)
- [FiniteBlocksAudit: 9 closures](../verification/focused-runs/FiniteBlocksAudit-20261006T000522.log)
- [FiniteHarmonicAudit: 8 closures](../verification/focused-runs/FiniteHarmonicAudit-20261006T002029.log)
- [FiniteCoherenceAudit: 16 closures](../verification/focused-runs/FiniteCoherenceAudit-20261006T004234.log)
- [HarmonicDeterminantAudit: 8 closures](../verification/focused-runs/HarmonicDeterminantAudit-20261006T010120.log)
- [FiniteCompletionAudit: 31 closures](../verification/focused-runs/FiniteCompletionAudit-20261006T010140.log)

All named closures are limited to `propext`, `Classical.choice`, and
`Quot.sound`; none contains `sorryAx` or a user axiom. These are successful
focused checks, not a full build. Some accepted harmonic modules retain
unused-section-variable warnings. Earlier unsuccessful attempts are retained
as historical evidence and are not used as accepted tuples. The final audit
terminated and its owned process group drained at 01:02:10 UTC.

## 6. Explicit downstream obligations

No literal Dolbeault forms/current complex, geometric adjoint or closed-range
theorem, geometric harmonic realization, integral-to-analytic comparison,
general spectral-basis existence, geometric spectral cutoff, infinite-product
convergence, heat/zeta regularization, analytic torsion, Quillen comparison,
arithmetic conjugation-fixed-fibre metric comparison, or graded/S6 comparison
is established by this finite tranche.

The thetaH0/H1/H2 definitions and accepted S6 and CUBE/MUM sources remain
unchanged. No replacement arithmetic cohomology, arbitrary torsion scalar,
conclusion-shaped Quillen comparison, or DRR-forcing normalization is added.
Nothing is merged into main.
