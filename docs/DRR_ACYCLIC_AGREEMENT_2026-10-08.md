# DRR: agreement of the original integral insertion constructions

This continues the actual geometric Čech/H⁰ realization published at `630a278`. The new result proves equality of the independently constructed `arithmeticInsertion` and `arithmeticAcyclicInsertion` as actual integral maps on the original S6 lines. No equality between those maps is a premise.

## Exact scope

The curve is a projective flat arithmetic curve, the coefficient sheaf is a locally rank-one module, and the effective Cartier divisor is finite flat over the base. The original fixed projective embedding, ambient Čech complex and finite-model S6 normalization are retained. The arithmetic frontend specialization uses the existing LCI curve producer.

The comparison is on the explicit full integral acyclic locus

\[
H^1(\mathcal X,N(-E))=0.
\]

It does not infer integral vanishing from generic or complexified vanishing. The actual insertion LES proves middle H¹ vanishing; finite-flat support proves the quotient finiteness, projectivity and H¹ vanishing. No independent kernel/middle cohomology model or determinant-map agreement is assumed.

## Determinants in arbitrary frames

`AcyclicRowCoordinates` proves that an actual geometric exact row, an integral row section and the actual quotient-coordinate equivalence give a genuine middle splitting. Its determinant in arbitrary intermediate frames times the finite product-row determinant is the original geometric row determinant. The quotient frame is the actual pullback of the geometric quotient frame, so its determinant is proved to be one. The independent middle-frame determinant is retained.

The degree-zero transport lemma applies to an actual chain map whose zero differentials and term maps have been separately proved. `CurveAcyclicDeterminantCoordinates` specializes this to the actual geometric middle map, with its original S6 normalization.

`ConcentratedInsertionSquare` proves the universal integral line-map square from the independently proved chain-map term identities and the row determinant identity. `CurveAcyclicInsertionSquare` specializes it to the original geometric producers, supplying all its map components and cohomological premises from proved curve theorems. It compares actual integral line maps. On pure tensors, the original normalized cone transport and finite insertion-coordinate formula give the two determinant scalars. Their product is exactly the geometric row scalar by the proved arbitrary-frame row identity. The original degree-one determinant is empty precisely on this full integral acyclic locus, so its graded exchange sign is proved to be one; no H¹ term is dropped outside that locus.

`CurveAcyclicH0Comparison` identifies the original model-to-H⁰ map on each actually constructed concentrated geometric model with deleting its empty degree-one term. This follows from the proved normalized S6 identity comparison between identical models and determinant data.

`CurveAcyclicInsertionComparison` connects these actual squares to the original nonacyclic insertion, first in the constructed geometric models and then in arbitrary independently chosen finite models using the previously proved source/target/lift coherence. The final arithmetic specialization is `arithmeticInsertion_eq_acyclic`. These are equalities of the original integral S6 maps, with source/target model comparisons supplied by previously proved normalization and coherence theorems. The small universal transport lemma composes these already proved diagrams; its hypotheses are fully discharged by the actual geometric specialization.

## Verification

The exhaustive focused gate passed 8,507 Lake jobs and checked every public/private/generated declaration in the six implementation modules: 30 declarations. The recursive union of axioms is exactly `propext`, `Classical.choice` and `Quot.sound`. All 482 local source files in the import closure passed the forbidden-placeholder/new-axiom scan. Source, configuration and compiler-chain hashes remained unchanged through the gate. No full repository build was run.

The adjacent [verification receipt](DRR_ACYCLIC_AGREEMENT_2026-10-08.verification.json) and [focused log](DRR_ACYCLIC_AGREEMENT_2026-10-08.focused-check.txt) record the actual target and frozen source closure. A few large geometric signatures are excluded only from optional premise-retrieval metadata; their proofs and every dependency remain in the exhaustive kernel audit.

## Remaining mathematical bridges

This does not prove H¹ vanishing for arbitrary coefficient lines, changes of projective embedding, iterated geometric divisor coherence, the identification of the ambient snake connecting map with the derived Ext connecting map, supported norm/Deligne-pairing realization, vertical insertion or absolute global Mumford integrality and normalization. GAGA bijectivity, integrated Hodge metrics and Quillen normalization remain analytic requirements. Neither full arithmetic DRR nor a genus-three BMY inequality follows from this checkpoint alone.
