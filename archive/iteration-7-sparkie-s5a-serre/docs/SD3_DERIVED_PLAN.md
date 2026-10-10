# Correct derived complex endpoint: required construction

This is a proof plan, not a completed theorem or a supplied hypothesis.

The requested ordinary cohomology perfectness is false over general bases, as recorded in S5A_STATEMENT_AUDIT.md. The correct principal object is the trace/evaluation-induced quasi-isomorphism between the dual of a derived global-sections model and the global-sections model of the reversed, canonical-twist-shifted finite twist complex.

## Actual objects needed

1. A bounded cochain complex in actual module sheaves on the existing P^N, whose terms carry explicit presentations as finite sums of finite-projective coefficient twists. The differential is an actual sheaf morphism; no desired duality belongs in the data.
2. The actual finite standard-cover Cech double complex of those terms, with vertical differential the already formalized Cech differential and horizontal differential induced by the given sheaf maps.
3. A total complex with the explicit sign convention d_total = d_Cech + (-1)^CechDegree d_internal, together with its comparison to the supported derived global-sections interpretation. Existing single-sheaf cohomology is not silently redefined as complex hypercohomology.
4. The reversed coefficient/twist complex with dual differential (-1)^(i+1) d^dual and the additional cohomological shift by N, and a trace/evaluation chain map between the actual models.
5. A proof that this chain map is a quasi-isomorphism. A bounded filtration/cone argument reducing to the checked individual-twist pairing is a possible route, but it still needs a checked totalization/comparison and exactness argument. Equal termwise ranks do not prove it.

The generic signed module-dual differential and evaluation adjointness source is separate from this geometric comparison. Neither a written differential formula nor its square-zero proof is reported as derived Serre duality.

## Ordinary cohomology consequence

After the derived equivalence is proved, an ordinary Hom-valued perfect cohomology pairing is available under hypotheses that remove the Ext obstruction, such as the relevant cohomology modules being projective. Those hypotheses must be explicit in that corollary and may not be inserted silently into the general derived theorem.

## Exact pinned totalization API located

The pinned Mathlib has `HomologicalComplex₂.total` and `HomologicalComplex₂.totalFunctor` in `Mathlib/Algebra/Homology/TotalComplex.lean`, built from the actual coproducts on fixed total degree. Its integer cochain convention is horizontal differential plus (-1)^horizontal-degree times vertical differential. Taking the existing Cech degree as horizontal degree matches the convention above.

The accepted project's Cech system/resolution files do not currently expose a `CochainComplex`/`HomologicalComplex` object for the coefficient cochains. Wrapping their already-proved differential into the categorical complex is new packaging; it must reuse their differential and square-zero theorem. This does not license constructing a second Cech resolution.

A source search of pinned `Mathlib/Algebra/Homology` did not locate a ready-made theorem asserting that a rowwise quasi-isomorphism induces a quasi-isomorphism of a bounded total complex. That search is an API finding, not a proof that no equivalent theorem exists. The required bounded filtration/cone argument remains an explicit proof obligation.
