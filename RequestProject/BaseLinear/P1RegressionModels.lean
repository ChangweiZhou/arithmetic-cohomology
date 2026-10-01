module

public import RequestProject.BaseLinear.P1Regression

/-!
# Round 4D (X): `ℙ¹` regression for an arbitrary geometric `𝓞_K`-model

For every finite projective `𝓞_K`-model `M` of the actual `𝓞_K`-linear Čech complex of `O(n)` on
`ℙ¹_{𝓞_K}` (two-chart cover, structure map `p1Base`), the general model duality (B11) of `M`,
transported along the canonical comparison `u : P_n → M` with the Round-3B model `p1OKModel`
(B12), agrees with the Round-4B theorem `p1_numberField_arithmetic_duality` after the identification
`p1DualIdent1/0` of the geometric dual complex:

  `p1NFDuality_h1 (χ ∘ u_*) = p1DualIdent1 (H¹(u†) (Φ¹_M χ))`,
  `p1NFDuality_h2 (χ ∘ u_*) = p1DualIdent0 (H⁰(u†) (Φ²_M χ))`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.P1Geom ArithCoh.P1Cech NumberField ArithCoh.NF

namespace ArithCoh.Curves

variable (K : Type) [Field K] [NumberField K] [TopologicalSpace (𝓞 K)] [DiscreteTopology (𝓞 K)]
  (n : ℤ) (M : OKGeomModel (p1Base (𝓞 K)) (P1Twist (𝓞 K) n) (p1Cover (𝓞 K)))
  [TopologicalSpace M.P0] [TopologicalSpace M.P1] [DiscreteTopology M.P1]

/-- `χ ↦ χ ∘ u_*` in degree 1, for the comparison `u : P_n → M` (B8). -/
def p1CmpDual1 : ContChar (H1cmp (M.d.restrictScalars ℤ)) ≃+ ContChar (H1ar (𝓞 K) n) :=
  dualCompactConeEquiv1 (projectiveModel_comparison_isQuasiIso (p1OKModel K n) M)

/-- `χ ↦ χ ∘ u_*` in degree 2. -/
def p1CmpDual2 : ContChar (H2cmp (M.d.restrictScalars ℤ)) ≃+ ContChar (H2ar (𝓞 K) n) :=
  dualCompactConeEquiv2 (projectiveModel_comparison_isQuasiIso (p1OKModel K n) M)

omit [TopologicalSpace M.P0] in
/-- **(B13) for an arbitrary `𝓞_K`-model of `ℙ¹`, degree 1** (commutative square). -/
theorem p1_regression_anyModel_h1 (χ : ContChar (H1cmp (M.d.restrictScalars ℤ))) :
    p1NFDuality_h1 K n (p1CmpDual1 K n M χ) =
      p1DualIdent1 K n (FiniteProjectiveModel.revCmpEquiv1 (p1OKModel K n) M
        (FiniteProjectiveModel.codiffDuality_h1 M χ)) :=
  (congrArg (p1DualIdent1 K n)
    ((FiniteProjectiveModel.geometricModel_codifferentDuality_independent (p1OKModel K n) M).1 χ) :)

omit [TopologicalSpace M.P0] in
/-- **(B13) for an arbitrary `𝓞_K`-model of `ℙ¹`, degree 2** (commutative square). -/
theorem p1_regression_anyModel_h2 (χ : ContChar (H2cmp (M.d.restrictScalars ℤ))) :
    p1NFDuality_h2 K n (p1CmpDual2 K n M χ) =
      p1DualIdent0 K n (FiniteProjectiveModel.revCmpEquiv0 (p1OKModel K n) M
        (FiniteProjectiveModel.codiffDuality_h2 M χ)) :=
  (congrArg (p1DualIdent0 K n)
    ((FiniteProjectiveModel.geometricModel_codifferentDuality_independent (p1OKModel K n) M).2.1 χ) :)

end ArithCoh.Curves
