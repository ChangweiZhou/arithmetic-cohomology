module

public import RequestProject.SerreLambda.ArithmeticSerreModelTraceComparison
public import RequestProject.SerreLambda.ArithmeticSerreDualModelDeterminant
public import RequestProject.SerreLambda.TwoTermInverseTransportHomotopy
public import RequestProject.SerreLambda.IntegralSerreDeterminantHomotopy

/-! Identification of the independently recomputed geometric Serre map with
the coherent determinant family. In particular, changing the reference finite
models does not merely define another conjugate family: the independently rebuilt model lifts
and trace assembly through the fixed geometric roof give that same map. The separate square for changing the line
sheaf itself still requires the original source-map/total-trace comparison. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (N : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))

/-- The S4-transported inverse really inverts the independently recomputed
geometric trace, by the actual comparison cycles and negative-dual homotopy. -/
def arithmeticSerreTwoTermInverseOnModels_geometric_homotopy :
    TwoTermHomotopy
      ((arithmeticSerreGeometricModelTrace C L hL M N).comp
        (arithmeticSerreTwoTermInverseOnModels C L hL M N)) (TwoTermHom.id _) := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := arithmeticSerreTargetFiniteModel C L hL
  have HP := (projectiveModel_cmp_trans M P M).some.trans
    (projectiveModel_cmp_refl M).some.symm
  have HQ := (projectiveModel_cmp_trans Q N Q).some.trans
    (projectiveModel_cmp_refl Q).some.symm
  have HD : TwoTermHomotopy
      ((dualHom (projectiveModel_comparison M P)).comp
        (dualHom (projectiveModel_comparison P M))) (TwoTermHom.id (DRR.dualD M.d)) := by
    simpa only [dualHom_comp, dualHom_id] using dualHomotopy HP
  exact twoTermInverseTransportHomotopy
    (arithmeticS3BSerreTwoTermComparison C L hL) (arithmeticS3BSerreTwoTermInverse C L hL)
    (dualHom (projectiveModel_comparison M P)) (dualHom (projectiveModel_comparison P M))
    (projectiveModel_comparison N Q) (projectiveModel_comparison Q N)
    (arithmeticSerreGeometricModelTrace C L hL M N)
    (arithmeticS3BSerreTwoTermInverse_homotopy C L hL) HD HQ
    (arithmeticSerreGeometricModelTrace_comparison C L hL M N).some

/-- Uniqueness through the actual geometric trace identifies its newly chosen
inverse with the S4-transported inverse. -/
theorem arithmeticSerreGeometricModelInverse_comparison :
    Nonempty (TwoTermHomotopy (arithmeticSerreGeometricModelInverse C L hL M N)
      (arithmeticSerreTwoTermInverseOnModels C L hL M N)) :=
  homotopy_of_comp_homotopy (arithmeticSerreGeometricModelTrace_isQuasiIso C L hL M N)
    (arithmeticSerreGeometricModelInverse C L hL M N)
    (arithmeticSerreTwoTermInverseOnModels C L hL M N)
    ((arithmeticSerreGeometricModelInverse_homotopy C L hL M N).trans
      (arithmeticSerreTwoTermInverseOnModels_geometric_homotopy C L hL M N).symm)

/-- Direct integral determinant assembly of the independent model's original
geometric trace inverse. -/
def arithmeticSerreLambdaGeometricOnModels
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K] LambdaLine q0.lattice q1.lattice :=
  (integralDualDeterminant p0 p1 M.d).trans
    (twoTermDetTransport p1.dual p0.dual q0 q1
      (arithmeticSerreGeometricModelInverse C L hL M N)
      (arithmeticSerreGeometricModelInverse_isQuasiIso C L hL M N))

/-- Exact geometric identification with the coherent model-and-basis family.
No determinant equality or desired Serre naturality is an input. -/
theorem arithmeticSerreLambdaGeometricOnModels_eq
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    arithmeticSerreLambdaGeometricOnModels C L hL M N p0 p1 q0 q1 =
      arithmeticSerreLambdaOnModels C L hL M N p0 p1 q0 q1 := by
  apply Eq.trans _ (arithmeticSerreLambdaDualOnModels_eq C L hL M N p0 p1 q0 q1)
  exact integralSerreDeterminant_homotopy p0 p1 q0 q1 M.d
    (arithmeticSerreGeometricModelInverse C L hL M N)
    (arithmeticSerreTwoTermInverseOnModels C L hL M N)
    (arithmeticSerreGeometricModelInverse_isQuasiIso C L hL M N)
    (arithmeticSerreTwoTermInverseOnModels_isQuasiIso C L hL M N)
    (arithmeticSerreGeometricModelInverse_comparison C L hL M N).some

end ArithCoh.SerreLambda
