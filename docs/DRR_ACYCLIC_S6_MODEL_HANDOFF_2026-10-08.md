# Normalized integral realization of acyclic geometric insertion on S6 lines

This continuation follows the actual filtration and geometric H⁰ insertion checkpoint `8ceca30`. It constructs the previously missing comparison with the independently defined chosen S6 finite-model line on the explicit H¹-acyclic locus. It does not claim full DRR or a Quillen isometry.

## Actual concentration and normalized transport

In `RequestProject/DRR/AcyclicModel.lean`, the actual integral condition `Subsingleton (TwoTermH1 d)` proves that the differential `d` is surjective. The proof uses vanishing of the full quotient by its integral range, rather than a generic rank calculation. The actual row is

\[
0\longrightarrow\ker d\longrightarrow P^0\xrightarrow{d}P^1\longrightarrow0.
\]

Projectivity of both finite-model terms and the actual integral section show that `ker d` is a projective direct summand. This projectivity is proved, not a new geometric assumption.

For an actual module `A`, its actual kernel equivalence `e : A ≃ ker δ`, and vanishing of the ambient integral cokernel, `concentratedModel e` constructs a genuine finite projective model of the same ambient complex `δ`, with terms `A` and `PUnit`. Its map to the ambient complex is `e` followed by the literal kernel inclusion. Its quasi-isomorphism is proved on both the actual kernel and full cokernel.

`zeroDeterminantData` uses the empty generic basis and proves its determinant lattice is precisely the integral unit lattice. `concentratedLambdaEquiv` removes that empty degree-one determinant using the established inverse-lattice evaluation. No generator of a nonzero projective determinant line is selected.

`modelToH0` uses the existing `modelDeterminantComparison` to this concentration model. It therefore retains the original normalized cone transport and its graded signs, rather than choosing a separate cohomology determinant normalization:

\[
\lambda(P)=\det_{\rm lat}(P^0)\otimes\det_{\rm lat}(P^1)^\vee
\xrightarrow{\sim}\det_{\rm lat}(A).
\]

`modelToH0_eq_of_comparison` proves independence from every genuine comparison over the ambient complex, up to the actual supplied chain homotopy. `modelToH0_modelChange` proves the integral commuting triangle for two independently chosen finite projective models by the previously verified model-comparison composition theorem. No determinant-line equality, new comparison unit or scalar identity is assumed.

## Geometric arithmetic-curve realization

`RequestProject/DRR/Divisor/CurveAcyclicModel.lean` takes an actual projective flat arithmetic curve, a locally rank-one sheaf, and explicit vanishing of its degree-one integral cohomology.

`curveAcyclicH0_projective` uses the actual common ambient Čech finite model and its full degree-one cohomology comparison to prove that the model differential is surjective. The preceding kernel direct-summand theorem then proves projectivity of the actual geometric H⁰ module via the checked kernel/sheaf comparison. Its finiteness is supplied by the existing geometric curve theorem.

`curveModelToH0` derives all these inputs and constructs the normalized comparison to the actual H⁰ determinant-image lattice. `curveModelToH0_modelChange` proves compatibility with changing the genuine finite model over that ambient complex.

For an LCI projective flat arithmetic curve, `arithmeticLambdaToH0` starts from exactly the existing `SerreLambda.arithmeticLambdaLine`, using its original chosen common Čech model and original `integralDeterminantData` frames. Thus this is a comparison with the independently defined S6 line, rather than a replacement definition of that line.

For a genuine finite-flat effective Cartier divisor `E` and line bundle `N`, assume

\[
H^1(X,N(-E))=0.
\]

The previously checked geometric insertion LES derives `H¹(X,N)=0`. The actual normalized comparisons for `N(-E)` and `N` conjugate the previously constructed genuine geometric H⁰ insertion into

\[
\boxed{
\lambda_{\rm S6}(N(-E))\otimes\det_{\rm lat}H^0(E,N|_E)
\xrightarrow{\sim}\lambda_{\rm S6}(N).
}
\]

This is `arithmeticAcyclicInsertion`. `arithmeticAcyclicInsertion_square` proves its realization on the actual H⁰ determinant lines equals the determinant map of the actual geometric kernel inclusion and restriction. No supplied S6 insertion map or assumed comparison equality is used. The comparison with the originally chosen S6 normalization is supplied by the genuine normalized integral model transport.

## Exact interfaces

| Namespace | Declaration | Inputs and output |
|---|---|---|
| `ArithCoh.DRR.AcyclicModel` | `surjective_of_H1_subsingleton` | Actual differential; vanishing full integral cokernel implies surjectivity |
| same | `kernelRow`, `kernel_projective` | Actual exact row and projective kernel of a surjective differential |
| same | `concentratedModel` | Finite projective actual H⁰, kernel equivalence, vanishing ambient H¹; constructs genuine model and quasi-isomorphism |
| same | `zeroDeterminantData`, `concentratedLambdaEquiv` | Empty determinant has the unit lattice; established evaluation deletes only that empty factor |
| same | `modelToH0`, `modelToH0_eq_of_comparison`, `modelToH0_modelChange` | Normalized actual integral model comparison, choice independence and commuting model-change triangle |
| `ArithCoh.DRR.Divisor` | `curveAcyclicH0_projective` | Actual curve/line bundle and H¹ vanishing; derives geometric H⁰ projectivity |
| same | `curveModelToH0`, `curveModelToH0_modelChange` | Genuine curve model to actual H⁰ determinant, with all geometric finite/projective inputs derived |
| same | `arithmeticLambdaToH0` | Original chosen-embedding S6 line to actual H⁰ determinant on the H¹-acyclic locus |
| same | `arithmeticAcyclicInsertion`, `arithmeticAcyclicInsertion_square` | Actual normalized S6 realization of finite-flat geometric insertion, assuming only kernel H¹ vanishing |

## Scope still open

The H¹-acyclic condition remains explicit. Nonzero integral H¹, including torsion, has not been discarded or replaced by its generic rank. This construction does not realize arbitrary nonacyclic insertion sequences, arbitrary changes of geometric embeddings/ambient presentations, the full geometric graded determinant functor, normalized Deligne pairing, absolute/global Mumford normalization or global node gluing.

No Hodge norm, analytic torsion or Quillen anomaly is imposed by these algebraic maps. The new comparison gives a concrete actual normalized integral line map for the acyclic coefficient sheaves; its analytic realization and spectral metric comparison remain with Sparkie's line-valued Dolbeault/Hodge work. Passing to complex scalars does not itself prove that metric comparison.

## Verification

The focused build and exhaustive two-module audit target is `RequestProject.DRR.Divisor.CurveAcyclicModelAudit`. It passed 8,471 Lake jobs and kernel-checked all 56 declarations in the two implementation modules (23 concentration/model declarations and 33 curve/S6 declarations), including public, private and generated declarations. Their combined axiom closure is exactly `propext`, `Quot.sound` and `Classical.choice`. The local source scan covered 446 Lean files and found no prohibited proof escapes. All frozen local source, import, configuration and compiler hashes remained unchanged.

The adjacent `.verification.json` and `.focused-check.txt` record the exact counts, axiom closure, frozen hashes, compiler execution chain and exact compiler output. This is a focused proof audit, not a full shared-tree build or a claim that full DRR is complete.
