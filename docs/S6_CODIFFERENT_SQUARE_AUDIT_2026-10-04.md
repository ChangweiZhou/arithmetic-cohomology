# Compact/discrete codifferent square: existing interface and missing link

This is a source audit, not a new proof or a replacement for the geometric
Serre comparison.

The integral compact/discrete machinery already exists:

- `Arith/Codifferent.lean` defines `Dinv S R = Hom_S(R,S)` and
  `CodifferentDual S R M = Hom_R(M,Dinv S R)`. `codifferentDualEquiv` is the
  actual adjunction to `Hom_S(M,S)`, with formulas `f ↦ (m ↦ f(m)(1))` and
  `g ↦ (m ↦ (a ↦ g(a*m)))`. `codifferentDualEquiv_naturality` proves its
  precomposition square for every actual R-linear map.
- `Arith/ReversedDual.lean` defines the negative-transpose codifferent
  differential `revD` and proves `codifferentDualEquiv_revD`, together with
  `revH0_equiv_zModel` and `revH1_equiv_zModel`. The latter keeps the entire
  cokernel.
- `Arith/CodifferentDuality.lean` supplies the actual continuous-character
  isomorphisms `compactCone_pontryagin_duality_h0/h1/h2` and their evaluation
  formulas. For finite projective O_K-models, `free_int_of_projective`
  supplies the finite/free abelian hypotheses.
- `Arith/ConeNaturality.lean` proves
  `compactCone_pontryagin_duality_natural_h1/h2` for a genuine commuting
  two-term square `(f0,f1,hf)`. Its reverse maps are the actual codifferent
  precomposition maps `revH1Map` and `revH0Map`.
- `Arith/CompactConeQuasiIso.lean` provides compact-cone maps, identity and
  composition laws, and `compactConeEquiv1_eq_of_homotopy`.
  `BaseLinear/OKModel.lean` provides restriction-of-scalars comparison and
  `okModel_compactCone_equiv` over the actual model maps/homotopies.
- `BaseLinear/OKDuality.lean` already packages
  `geometricModel_codifferentDuality` and
  `geometricModel_codifferentDuality_independent` for arbitrary finite
  projective O_K-models, together with the actual reverse comparison maps.
  `curve_OK_codifferentDuality` is the geometric-model endpoint and explicitly
  leaves identification with the dualizing sheaf open.
- `NumberField/Codifferent.lean` already proves `NF.dinv_invertible`,
  `NF.dinv_projective`, and `NF.dinv_finite`, using the actual codifferent
  ideal without choosing a generator. `SheafCohomology/CoeffSheaf.lean` has
  the basis-free finite-projective `homDualTensorEquiv`;
  `PNSerreDuality/ProjectiveTensorDuality.lean` supplies tensor-dual evaluation
  and naturality. These ingredients should be reused. The P1-specific actual
  geometric coefficient/absolute-duality comparisons also already exist in
  `P1TwistDinv`, `P1SheafDuality`, and `NumberField/P1Duality`.

The new ambient trace currently targets `dualCx P N`, whose coefficients are
R itself: `Hom_R(P,R)`. The compact/discrete consumer instead uses
`Hom_R(P,Dinv Z R)`. These targets are different. Restricting scalars or
invoking a field dual does not supply the missing codifferent twist.

The remaining specific link is to feed the eventual **actual** integral Serre
two-term map into this existing naturality square. Reuse the existing
basis-free coefficient equivalences, assemble their chain-level compatibility
between the codifferent-twisted ordinary dual and `CodifferentDual`, and supply
the corresponding actual general-curve geometric/cohomological tensor
comparison. The resulting square must commute
for the same chosen-model maps and homotopies and the actual trace
normalization. No geometric Serre map with this codifferent target is
currently constructed in the inspected files.

This does not call for rebuilding codifferent projectivity, model-independent
compact duality, compact cones, or Pontryagin duality. It
requires a checked bridge from the eventual geometric Serre comparison to
their existing integral, codifferent-valued consumer. The full torsion
cokernels and the negative transpose must remain visible throughout.
