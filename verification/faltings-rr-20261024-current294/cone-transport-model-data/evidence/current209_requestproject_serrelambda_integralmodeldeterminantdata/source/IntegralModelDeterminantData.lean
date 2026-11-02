module
public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransportData
public import RequestProject.BaseLinear.ProjectiveModel
public import RequestProject.BaseLinear.ProjectiveModelComparison

/-!
Current endpoint data owner: only the original actual model-map definition.
Identity, composition and choice-independence proofs remain in the full
uncompiled compatibility continuation, not in this owner.
 Integral determinant comparisons of the existing finite projective models.
The maps are induced by the actual S4 comparison maps over the common complex.
Their identity, composition and choice independence follow from proved chain
homotopies, not from Picard-class equality. -/
@[expose] public section
noncomputable section
universe u v
namespace ArithCoh.SerreLambda
variable {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]
  [FaithfulSMul R K] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] {δ : C0 →ₗ[R] C1}
  (M N T : FiniteProjectiveModel R δ)
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (q0 : IntegralDeterminantData R K N.P0) (q1 : IntegralDeterminantData R K N.P1)
  (s0 : IntegralDeterminantData R K T.P0) (s1 : IntegralDeterminantData R K T.P1)

/-- The integral line map of the original S4 model comparison. -/
def modelDeterminantComparison :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  twoTermDetTransport p0 p1 q0 q1 (projectiveModel_comparison M N)
    (projectiveModel_comparison_isQuasiIso M N)

end ArithCoh.SerreLambda
