module
public import RequestProject.SerreLambda.IntegralDeterminantComposition
public import RequestProject.BaseLinear.ProjectiveModel
public import RequestProject.BaseLinear.ProjectiveModelComparison

/-! Integral determinant comparisons of the existing finite projective models.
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

/-- Every actual comparison over the common complex induces this same line map. -/
theorem modelDeterminantComparison_unique
    (f : TwoTermHom M.d N.d) (hf : IsQuasiIso f)
    (H : TwoTermHomotopy (N.toC.comp f) M.toC) :
    twoTermDetTransport p0 p1 q0 q1 f hf =
      modelDeterminantComparison M N p0 p1 q0 q1 := by
  obtain ⟨h⟩ := projectiveModel_comparison_unique M N f H
  exact (twoTermDetTransport_homotopy p0 p1 q0 q1 h hf
    (projectiveModel_comparison_isQuasiIso M N)).symm

/-- The actual line comparison for one model is the identity. -/
theorem modelDeterminantComparison_refl :
    modelDeterminantComparison M M p0 p1 p0 p1 =
      LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice) := by
  obtain ⟨h⟩ := projectiveModel_cmp_refl M
  exact (twoTermDetTransport_homotopy p0 p1 p0 p1 h (isQuasiIso_id M.d)
    (projectiveModel_comparison_isQuasiIso M M)).trans
      (twoTermDetTransport_id p0 p1 M.d)

/-- Three independently chosen actual finite models give a commuting triangle
of integral determinant lines. -/
theorem modelDeterminantComparison_trans :
    (modelDeterminantComparison M N p0 p1 q0 q1).trans
      (modelDeterminantComparison N T q0 q1 s0 s1) =
        modelDeterminantComparison M T p0 p1 s0 s1 := by
  obtain ⟨h⟩ := projectiveModel_cmp_trans M N T
  unfold modelDeterminantComparison
  rw [← twoTermDetTransport_comp p0 p1 q0 q1 s0 s1]
  exact (twoTermDetTransport_homotopy p0 p1 s0 s1 h
    ((projectiveModel_comparison_isQuasiIso N T).comp
      (projectiveModel_comparison_isQuasiIso M N))
    (projectiveModel_comparison_isQuasiIso M T)).symm

end ArithCoh.SerreLambda
