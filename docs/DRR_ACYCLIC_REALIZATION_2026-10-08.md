# DRR: actual Čech naturality and acyclic geometric model realization

This extends the published finite-kernel-model coherence at `7cccce0`. It uses the original ambient Čech complex, actual divisor sheaf inclusion/restriction, actual Ext cohomology and independently normalized S6 model comparisons. No required map equality is a new input.

## Actual coefficient maps

`ModuleCohomologyNaturality` proves, in every degree, that the existing base-linear closed-immersion cohomology transport commutes with the existing coefficient-sheaf cohomology maps. The underlying module direct-image map is identified with its actual abelian-sheaf direct image on sections. The existing derived Ext naturality then supplies the square, including the canonical transported base action.

`CommonCechH0Naturality` proves that the singleton cocycle of a global section commutes with the actual module Čech map. It uses the original H⁰-to-sections identification, then the proved closed-immersion naturality, to establish `commonCechTruncationH0_naturality` for the existing comparison to curve sheaf H⁰.

`CurveInsertionH0Naturality` specializes this to the actual divisor sequence. The ambient Čech kernel inclusion induces `acyclicInsertionInjection`, and the quotient projection induces `acyclicInsertionRestriction` on the actual finite divisor. These two statements require no H¹ vanishing.

## Actual models on the integral acyclic locus

The remaining constructions restrict to the explicit locus

\[
H^1(\mathcal X,N(-E))=0
\]

for the full integral cohomology module. This is an acyclic-locus premise, not a theorem of vanishing for arbitrary coefficient lines. The existing genuine geometric LES and finite-flat support derive the required middle and quotient vanishing. Finiteness and integral projectivity of the H⁰ modules are the existing geometric outputs.

For any integral section `s` of the actual geometric H⁰ row, `CurveAcyclicCycleLift` constructs a literal cycle-valued lift in the original ambient middle complex:

\[
Q \xrightarrow{e_Q} H^0(E,N|_E)
  \xrightarrow{s} H^0(\mathcal X,N)
  \xrightarrow{e_N^{-1}} \ker(d_N).
\]

Its original quotient projection is exactly the identity on `Q`. The compatible finite extension block is zero because this lift consists of actual cycles and the finite kernel model is its actual geometric H⁰ concentrated in degree zero.

The actual degree-zero middle splitting is

\[
\theta(a,q)=i(a)+s(e_Q(q)).
\]

`CurveAcyclicMiddleComparison` constructs its integral chain map, proves the term bijections and the strict original ambient augmentation triangle, and identifies its determinant transport with the original S6 normalized comparison using the existing uniqueness theorem. No ambient homotopy or determinant normalization is assumed.

`AcyclicTermTransport` independently computes this original normalized cone transport between concentrated complexes in actual transported generic frames. The scalar is one in those frames; deleting the empty degree-one determinant gives the literal coordinate identity. This does not assert a scalar-one comparison in arbitrary unrelated frames.

`AcyclicFrameTransport` then computes the same genuine cone transport in arbitrary independently supplied frames. The actual frame-change determinant is retained, with its rank equality derived from the actual integral equivalence. It is not replaced by one.

Finally, `curveInsertionToModel_acyclicReduction` reduces the published nonacyclic insertion with arbitrary source and target finite models to these actual geometric H⁰ models and the constructed row-section lift. Its equality retains the original normalized S6 comparisons before and after insertion, as actual integral line maps.

## Verification

The adjacent focused receipt and build log exhaustively audit all public/private/generated declarations in the eight new implementation modules, allow only the standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, scan the local source import closure for proof placeholders and new axiom commands, and verify unchanged source/configuration/compiler-chain hashes. The focused gate passed 8,501 Lake jobs and checked 86 declarations over a 476-file local source closure. All source, configuration and compiler-chain hashes stayed unchanged. The optional theorem-search premise index omits the large `curveInsertionToModel_acyclicReduction` signature to avoid expensive indexing; this does not omit it or any generated dependency from the exhaustive kernel audit. No additional full repository build is claimed.

## Exact remaining bridge

This proves genuine model and cohomology compatibility. The final equality with the separately defined `arithmeticAcyclicInsertion` still requires the determinant-coordinate square in the arbitrary intermediate middle frames selected by `curveInsertionFromLift`. The transported-frame scalar-one theorem alone does not establish that equality. In particular, the older frontend's geometric row determinant must be identified with the actual product-row insertion followed by the actual middle comparison; no conclusion of that form is assumed here.

Changes of projective embedding, geometric iterated-divisor coherence, the ambient snake/derived Ext connecting comparison, supported norm/Deligne realization, vertical insertion and absolute global Mumford integrality/normalization also remain separate. GAGA bijectivity and actual integrated Hodge/Quillen comparison are analytic obligations. Neither full arithmetic DRR nor a genus-three BMY inequality is asserted.
