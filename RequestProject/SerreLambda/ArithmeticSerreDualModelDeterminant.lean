module

public import RequestProject.SerreLambda.ArithmeticSerreModelDeterminant
public import RequestProject.SerreLambda.IntegralDualDeterminantCoherence

/-! Identification of the coherent finite-model Serre family with the direct
negative-dual determinant assembly on each actual model. This uses proved
duality naturality and the original S4 comparison homotopies, rather than
defining the comparison square as a hypothesis. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

section ModelDuality
variable {R K : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {C0 C1 : Type} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] {δ : C0 →ₗ[R] C1}
  (M N : FiniteProjectiveModel R δ)
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (q0 : IntegralDeterminantData R K N.P0) (q1 : IntegralDeterminantData R K N.P1)

/-- The actual negative-dual map associated with the reverse S4 comparison
intertwines the two normalized determinant dualities. This also permits
different determinant bases on the very same model. -/
theorem modelDeterminantComparison_dual :
    (integralDualDeterminant p0 p1 M.d).trans
      (twoTermDetTransport p1.dual p0.dual q1.dual q0.dual
        (dualHom (projectiveModel_comparison N M))
        (dualHom_isQuasiIso _ (projectiveModel_comparison_isQuasiIso N M))) =
      (modelDeterminantComparison M N p0 p1 q0 q1).trans
        (integralDualDeterminant q0 q1 N.d) := by
  let B := twoTermDetTransport p1.dual p0.dual q1.dual q0.dual
    (dualHom (projectiveModel_comparison N M))
    (dualHom_isQuasiIso _ (projectiveModel_comparison_isQuasiIso N M))
  apply LinearEquiv.ext
  intro x
  have h := congrArg (fun e => B (e (modelDeterminantComparison M N p0 p1 q0 q1 x)))
    (integralDualDeterminant_naturality q0 q1 p0 p1
      (projectiveModel_comparison N M) (projectiveModel_comparison_isQuasiIso N M))
  have hcycle : modelDeterminantComparison N M q0 q1 p0 p1
      (modelDeterminantComparison M N p0 p1 q0 q1 x) = x :=
    congrArg (fun e => e x)
      ((modelDeterminantComparison_trans M N M p0 p1 q0 q1 p0 p1).trans
        (modelDeterminantComparison_refl M p0 p1))
  change B (integralDualDeterminant p0 p1 M.d
      (modelDeterminantComparison N M q0 q1 p0 p1
        (modelDeterminantComparison M N p0 p1 q0 q1 x))) =
    B (B.symm (integralDualDeterminant q0 q1 N.d
      (modelDeterminantComparison M N p0 p1 q0 q1 x))) at h
  rw [hcycle, LinearEquiv.apply_symm_apply] at h
  exact h

end ModelDuality

section DualFamily
variable {R K : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {C0 C1 D0 D1 : Type}
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup D0] [Module R D0] [AddCommGroup D1] [Module R D1]
  {δ : C0 →ₗ[R] C1} {ε : D0 →ₗ[R] D1}
  (M P : FiniteProjectiveModel R δ) (Q N : FiniteProjectiveModel R ε)
  (a0 : IntegralDeterminantData R K M.P0) (a1 : IntegralDeterminantData R K M.P1)
  (p0 : IntegralDeterminantData R K P.P0) (p1 : IntegralDeterminantData R K P.P1)
  (q0 : IntegralDeterminantData R K Q.P0) (q1 : IntegralDeterminantData R K Q.P1)
  (b0 : IntegralDeterminantData R K N.P0) (b1 : IntegralDeterminantData R K N.P1)
  (u : TwoTermHom (DRR.dualD P.d) Q.d) (hu : IsQuasiIso u)

/-- Prove determinant transport with the middle inverse kept abstract.
The geometric specialization supplies its actual trace-induced inverse;
no comparison square is an input to this identity. -/
theorem integralDualModelMapFamily_eq :
    (integralDualDeterminant a0 a1 M.d).trans
      (twoTermDetTransport a1.dual a0.dual b0 b1
        ((projectiveModel_comparison Q N).comp
          (u.comp (dualHom (projectiveModel_comparison P M))))
        ((projectiveModel_comparison_isQuasiIso Q N).comp
          (hu.comp (dualHom_isQuasiIso _ (projectiveModel_comparison_isQuasiIso P M))))) =
      integralModelMapFamily P Q p0 p1 q0 q1
        ((integralDualDeterminant p0 p1 P.d).trans
          (twoTermDetTransport p1.dual p0.dual q0 q1 u hu)) M N a0 a1 b0 b1 := by
  have hd := dualHom_isQuasiIso _ (projectiveModel_comparison_isQuasiIso P M)
  rw [twoTermDetTransport_comp a1.dual a0.dual q0 q1 b0 b1
      (u.comp (dualHom (projectiveModel_comparison P M))) (projectiveModel_comparison Q N)
      (hu.comp hd) (projectiveModel_comparison_isQuasiIso Q N),
    twoTermDetTransport_comp a1.dual a0.dual p1.dual p0.dual q0 q1
      (dualHom (projectiveModel_comparison P M)) u hd hu,
    ← LinearEquiv.trans_assoc, ← LinearEquiv.trans_assoc,
    modelDeterminantComparison_dual M P a0 a1 p0 p1]
  rfl

end DualFamily

section Arithmetic
attribute [local irreducible] commonCechFiniteModel arithmeticSerreTarget
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (N : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))

/-- An actual negative-reversed-dual-to-target chain map on arbitrary models,
obtained by composing the original geometric inverse with genuine S4 maps. -/
def arithmeticSerreTwoTermInverseOnModels : TwoTermHom (DRR.dualD M.d) N.d :=
  (projectiveModel_comparison (arithmeticSerreTargetFiniteModel C L hL) N).comp
    ((arithmeticS3BSerreTwoTermInverse C L hL).comp
      (dualHom (projectiveModel_comparison
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) M)))

/-- The displayed actual chain map is a quasi-isomorphism, including the
entire cokernel; this is proved from the genuine three constituent maps. -/
theorem arithmeticSerreTwoTermInverseOnModels_isQuasiIso :
    IsQuasiIso (arithmeticSerreTwoTermInverseOnModels C L hL M N) :=
  (projectiveModel_comparison_isQuasiIso (arithmeticSerreTargetFiniteModel C L hL) N).comp
    ((arithmeticS3BSerreTwoTermInverse_isQuasiIso C L hL).comp
      (dualHom_isQuasiIso _ (projectiveModel_comparison_isQuasiIso
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL) M)))

/-- Direct integral negative-dual determinant assembly on each source model. -/
def arithmeticSerreLambdaDualOnModels
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K] LambdaLine q0.lattice q1.lattice :=
  (integralDualDeterminant p0 p1 M.d).trans
    (twoTermDetTransport p1.dual p0.dual q0 q1
      (arithmeticSerreTwoTermInverseOnModels C L hL M N)
      (arithmeticSerreTwoTermInverseOnModels_isQuasiIso C L hL M N))

/-- The direct dual assembly agrees with the coherent transported geometric
map, so the model-family coherence applies to the actual dual construction. -/
theorem arithmeticSerreLambdaDualOnModels_eq
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    arithmeticSerreLambdaDualOnModels C L hL M N p0 p1 q0 q1 =
      arithmeticSerreLambdaOnModels C L hL M N p0 p1 q0 q1 := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := arithmeticSerreTargetFiniteModel C L hL
  let b0 := integralDeterminantData (𝓞 K) K P.P0
  let b1 := integralDeterminantData (𝓞 K) K P.P1
  let c0 := integralDeterminantData (𝓞 K) K Q.P0
  let c1 := integralDeterminantData (𝓞 K) K Q.P1
  exact integralDualModelMapFamily_eq M P Q N p0 p1 b0 b1 c0 c1 q0 q1
    (arithmeticS3BSerreTwoTermInverse C L hL)
    (arithmeticS3BSerreTwoTermInverse_isQuasiIso C L hL)

end Arithmetic
end ArithCoh.SerreLambda
