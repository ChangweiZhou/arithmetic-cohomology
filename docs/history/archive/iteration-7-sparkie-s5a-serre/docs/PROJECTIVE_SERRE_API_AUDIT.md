# Exact accepted API audit for S5A

Base: accepted S4 97ee96adfef2ba5f5631688156936de84533f0aa.
Mathlib pin: 8f9d9cff6bd728b17a24e163c9402775d9e6a365; Lean 4.28.0.

## Existing actual geometry/cohomology
- `ArithCoh.Projective.PNTwist` in ProjectiveTwists/PNTwist.lean is the one actual sheaf definition; no second model is introduced.
- `PNTwist_mul`, `twistChartSections_mul`, `PNTwist_mul_res` in PNTwistMultiplication.lean already give section-bilinear multiplication compatible with actual restrictions. That file expressly does not assert a sheaf tensor product construction. A cohomological product bridge remains to be constructed.
- `ArithCoh.PNCoh.H0Idx`, `pn_sheafH0_equiv_finsupp`, `pn_sheafHN_equiv`, `pn_sheafHN_equiv_cech` in PNMain.lean expose the exact bases and the top Cech comparison. Positive dimension is explicit.
- `ArithCoh.PNCoh.TopIdx`, `topIdxEquiv` in PNTop.lean identify top exponents as -(b_i+1).
- `ArithCoh.ProjectiveFiniteness.p0TwistH0LaurentEquiv` in P0Twist.lean covers every integer twist at N=0 with its actual canonical R-action. The positive-dimensional nonnegative H0 basis must not be reused for negative twists at N=0.
- `PNTwist_p1_iso` and its local-frame identities are in PNTwistP1Comparison.lean. `pn1_sheafH_linearEquiv` is in PNCohomology/P1LinearAgreement.lean; equality of ranks is insufficient for residue normalization.
- `PNTwistProjectiveCoefficient_cohomology` in TwistGeneration/ProjectiveCoefficients.lean is the actual finite-projective coefficient comparison, without a chosen basis.

## Pinned Mathlib algebra
- LinearAlgebra/Dual/Basis.lean: `Module.Basis.toDual`, `toDual_apply`, `toDualEquiv`, `dualBasis` give identity-matrix perfectness for the explicitly available finite monomial basis. These are usable for the free twist cohomology only.
- LinearAlgebra/Dual/Lemmas.lean: `TensorProduct.dualDistrib` and `dualDistribEquiv` require checking hypotheses before applying to finite-projective coefficients; the basis-based variants do not supply a basis-free theorem for nonfree modules.
- LinearAlgebra/ExteriorPower/{Basic,Basis,Pairing}.lean supply exterior-power algebra. They do not by themselves identify projective-space differentials with a canonical twist.
- AlgebraicGeometry/Modules contains Presheaf.lean, Sheaf.lean, Tilde.lean. The accepted repository's actual tensor/coefficient constructions must be reused rather than assuming an absent projective-space cotangent API.

## Identified new obligations
Actual section multiplication must descend through the existing Cech class to a base-linear H0 × HN product, with a Laurent multiplication compatibility theorem. Coordinate vector-space equivalences alone do not discharge this obligation. Trace normalization and the pairing matrix can then be checked on explicit monomials. Complex duality needs actual signed differentials and a derived quasi-isomorphism, not a false ordinary-Hom cohomology assertion (see S5A_STATEMENT_AUDIT.md).

### Additional exact pinned declarations
`Module.IsReflexive` and `Module.evalEquiv` are in Dual/Defs.lean; the finite-projective instance is in Dual/Lemmas.lean, so reverse evaluation need not choose a basis. `Module.dual_projective` and `Module.dual_finite` are also available for finite projective modules. `TensorProduct.finsuppScalarRight` in LinearAlgebra/DirectSum/Finsupp.lean and `Finsupp.lsum` in LinearAlgebra/Finsupp/LSum.lean give a basis-free coefficient-duality construction using only the already explicit monomial index set. `TensorProduct.dualDistribEquiv` itself requires both modules finite free and cannot simply be applied to a nonfree projective coefficient.

Ring-theoretic Kaehler APIs occur in RingTheory/Kaehler and RingTheory/{Smooth,Etale}/Kaehler.lean. No projective-space Euler/determinant comparison is assumed from these ring-level files. Actual sheaf tensor infrastructure is being supplied once by the coordinated S5B module RelativeCanonical/SheafTensor.lean.

## Laurent multiplication instance warning
The accepted additive Laurent type `L` is a Finsupp, whereas `LR` is its group-algebra presentation. Lean can select pointwise Finsupp multiplication even when operands are annotated with the reducibly equal LR type. S5A therefore defines `laurentProduct` with the explicit `AddMonoidAlgebra.instMul` dictionary. Every cohomological multiplication comparison must use this convolution, not unqualified multiplication on L.

## P1 normalization bookkeeping
Both the accepted finite-Cech differential and the existing two-open differential use `right restriction - left restriction` (TwoOpenSections.twoOpenD and Geometry/P1TwistSections.geometricCechD). In the X0 frame on P1, the homogeneous monomial X0^b0 X1^b1 becomes x^b1, while its complementary top Laurent monomial becomes x^(-b1-1). Thus the intended residue normalization is +1 on the all-minus-one top generator. This is the normalization to prove compatible through `pn1_sheafH_linearEquiv`; matching dimensions alone does not prove the comparison diagram.

### Exact further algebra declarations inspected
ExteriorPower/Basic.lean supplies `exteriorPower.ιMulti`, `exteriorPower.linearMap_ext`, and `exteriorPower.alternatingMapLinearEquiv`; ExteriorPower/Pairing.lean supplies `exteriorPower.toTensorPower`, `exteriorPower.alternatingMapToDual`, `exteriorPower.pairingDual`, and its explicit alternating-generator pairing theorem `pairingDual_ιMulti_ιMulti`. RingTheory/Kaehler/Basic.lean supplies `KaehlerDifferential`, `KaehlerDifferential.D`, and `Derivation.liftKaehlerDifferential` with the universal-property uniqueness theorem. These are ring/module-level tools, not a proved Euler sequence on the actual projective scheme.

RingTheory/Kaehler/Polynomial.lean also supplies `KaehlerDifferential.mvPolynomialEquiv`, `KaehlerDifferential.mvPolynomialBasis`, and `KaehlerDifferential.polynomialEquiv`.

## Nonfree coefficient regression availability
BaseLinear/Round4DTests.lean contains the generic codifferent `DinvK K` finite-projective rank-one fixture, explicitly described as possibly nonfree and used without a basis. No concrete number field together with a checked nonfreeness proof was found in the accepted coefficient-test files. The available regression can therefore test the basis-free codifferent family; it must not be reported as a concrete witness of nonfreeness.

## Corrected SD3 infrastructure boundary
The accepted relevant modules expose actual sheaf H^q and two-term arithmetic models, but no bounded twist-complex total-Cech/hypercohomology comparison was found. The true derived SD3 requires constructing that interface and proving the actual trace/evaluation map is a quasi-isomorphism. Signed differential identities alone are insufficient, and no ordinary-Hom perfectness claim for torsion cohomology is substituted.
