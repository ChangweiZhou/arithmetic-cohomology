# DRR: actual positive lines supply the insertion acyclicity witness

`CurvePositiveInsertionAgreement` connects the proved equality of the original arithmetic insertion frontends to actual coefficient lines whose full integral H¹ vanishing is derived from geometric Serre vanishing.

For an existing projective flat arithmetic curve C, a finite-flat effective Cartier divisor E and a locally rank-one module sheaf L, the coefficient is the actual sheaf

\[
N_n=(L\otimes\mathcal O_X(n))(E).
\]

The ample twist comes from C's original projective embedding. The positive Cartier twist is constructed from inverse ideal frames. The code supplies local rank-one frames and the genuine sheaf isomorphism

\[
N_n(-E)\simeq L\otimes\mathcal O_X(n).
\]

The independently proved geometric Serre theorem gives an n₀ such that the right-hand side has full integral H¹=0 for every n≥n₀. Its actual cohomology isomorphism transports this to the insertion kernel. `curvePositiveInsertion_eventually_acyclic` has no supplied cohomological vanishing premise.

For the existing LCI arithmetic-curve frontend, `arithmeticInsertion_eventually_eq_acyclic` constructs that integral vanishing witness and proves equality of `arithmeticInsertion` and `arithmeticAcyclicInsertion` for every sufficiently positive member. It uses the previously proved actual-map agreement, with the original S6 determinant normalization. Equality of the two maps is not a premise, nor is vanishing inferred from a generic or complexified fibre. The threshold is existential; no explicit numerical bound is asserted.

## Verification

The producer focused build passed 8,517 Lake jobs. The exhaustive focused audit passed 8,518 jobs and checked all 6 public/private/generated producer declarations. Its recursive axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`. All 493 local source files in the frozen import closure passed the forbidden-placeholder/new-axiom scan. Source, configuration and compiler-chain hashes remained unchanged. No full repository build was run.

The adjacent [verification receipt](DRR_POSITIVE_INSERTION_2026-10-08.verification.json) and [focused log](DRR_POSITIVE_INSERTION_2026-10-08.focused-check.txt) preserve the actual command and frozen closure. The large eventual arithmetic map signature is excluded only from optional premise-retrieval metadata; its proof and dependencies remain in the exhaustive kernel audit.

## Remaining scope

This supplies a positive-line acyclic consumer at the original fixed embedding. It does not prove integral H¹ vanishing for arbitrary unmodified lines, universal horizontal presentations, embedding or iterated geometric divisor coherence, supported norm/Deligne comparison, vertical insertion or the global normalized Mumford section. Actual Hodge/GAGA/Quillen comparison and full arithmetic DRR remain separate mathematical requirements.
