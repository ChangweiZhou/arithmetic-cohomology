# Actual holomorphic complex-line frame transitions

The geometric bridge now compiles, and its plain audit records exact declaration types and 20 standard-three axiom closures. Four local frame-covariant dbar lemmas and five actual geometric specializations also compile with the same closures. No full repository build was run for this checkpoint.

## Constructed geometric content

The line is the actual `complexLine C σ L`. `complexLine_exists_scalarFrame` obtains a genuine local scalar frame from `LocallyRankOne L`. The transition is the existing algebraic section `lineTransition` between actual `ModuleTrivialOn` frames, evaluated through the actual complex point's structure-sheaf ring homomorphism.

The checked convention is A-coordinate = g_AB × B-coordinate. The bridge proves the self, composition and reverse-product identities, their pointwise evaluations, nonvanishing, restriction compatibility, and the coefficient transformation of actual regular sections. Analyticity comes from regular-section evaluation on principal chart restrictions.

The endpoint `complexLineTransition_exists_commonPrincipal` uses:

- `K : Type`, `[Field K]`, `[NumberField K]`, the actual `ProjectiveFlatRelativeCurve K`, and `σ : K →+* ℂ`;
- smooth relative dimension one of the actual generic-fibre morphism;
- the actual coefficient module sheaf L and two genuine `complexLine` frames on opens U,V;
- points in two chosen affine charts whose scheme-valued morphisms agree in the complex fibre, lying in both chart sources and both frame domains.

It constructs a common principal open inside U and V, a common point and compatible chart restrictions. On the resulting nonempty open overlap it derives two analytic nowhere-zero transition functions with g_AB(z)·g_BA(T(z))=1. Common-refinement existence, transition analyticity and the inverse identity are conclusions, not supplied hypotheses. The complete elaborated declaration types are in the adjacent compiler output.

## Differential law

The four additional theorems in `ChartFrameDbarCovariance` prove locality and the product/chain transformation of the actual `localDbar` and `localDbarForm`. If f = g·(t∘T) near z, t is real differentiable at T(z), and g,T have complex derivatives at z, then

`localDbar f z = g z * localDbar t (T z) * star (deriv T z)`

with the theorem stated using the supplied actual derivative value. The one-form version is equality with `g z • (localDbarForm t (T z)).comp (fderiv ℝ T z)`. The differentiated transition law is proved from the degree-zero coefficient relation. The five theorems in `ComplexFibreFrameDbarCovariance` now make that application to genuine complexLine frames. They prove the actual frame derivative and actual coordinate derivative from geometry, the single-chart product law, and scalar/one-form covariance from coefficient agreement on the actual overlap. No transition analyticity or differentiated gluing identity is assumed.

## Validation and remaining scope

Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; all successful new-source/audit commands exited zero. The 20 geometric, 4 generic differential and 5 actual differential named closures contain exactly `propext`, `Classical.choice`, and `Quot.sound`. Twenty-eight missing accepted dependencies were built to supply compiled inputs. The adjacent JSON records successful commands, source hashes and the two ordinary failed draft attempts and their repairs.

A frame-subordinate global coefficient-family complex remains to be constructed. This result does not identify Dolbeault cohomology with sheaf cohomology, prove a harmonic realization, compare integral determinant lattices or Quillen norms, or complete DRR. The [shared work split](DRR_SHARED_OWNERSHIP_2026-10-08.md) assigns those remaining interfaces. The old [draft handoff](COMPLEX_LINE_TRANSITIONS_DRAFT_2026-10-08.md) remains as its historical source snapshot; the corrected source files in this checkpoint are the checked versions.
