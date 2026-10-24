import FaltingsRRActualFinitePointModelComparison
import RequestProject.SerreLambda.IntegralModelDeterminantData
import FaltingsRRActualArithmeticPointDeterminant04
import FaltingsRRActualArithmeticPointHelpers06

/-! CHECKED COMPONENT SOURCE. The literal determinant comparison of two
finite projective models over the SAME original common Cech truncation
acts as the identity on the original complex HR determinant. This is the
independent-middle map needed by the original arithmetic insertion; it
introduces no alternative lambda coordinate or cohomology comparison. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open scoped Classical TensorProduct
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
local macro "modelPointCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section SameTruncation
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (σ : K →+* ℂ)
variable (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
  (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
  (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
  (q1 : IntegralDeterminantData (𝓞 K) K N.P1)
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) M.P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) M.P1
local notation "W₀" => complexTerm (R := 𝓞 K) (K := K) N.P0
local notation "W₁" => complexTerm (R := 𝓞 K) (K := K) N.P1
local notation "eM₀" => originalRRFiniteModelPointH0 C L hL M σ
local notation "eM₁" => originalRRFiniteModelPointH1 C L hL M σ
local notation "eN₀" => originalRRFiniteModelPointH0 C L hL N σ
local notation "eN₁" => originalRRFiniteModelPointH1 C L hL N σ

/-- Readback of the existing modelDeterminantComparison on the SAME
original H0 and FULL H1 carriers. The only scalar/sign information comes
from the accepted integral transport; no comparison scalar is supplied. -/
theorem originalModelDeterminantComparison_point :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ :=
      (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p0)
    letI : InnerProductSpace.Core ℂ V₁ :=
      (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p1)
    letI : InnerProductSpace.Core ℂ W₀ :=
      (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q0)
    letI : InnerProductSpace.Core ℂ W₁ :=
      (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q1)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : NormedAddCommGroup W₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := W₀)
    letI : NormedAddCommGroup W₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := W₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ W₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ W₁ := InnerProductSpace.ofCore _
    ((modelDeterminantComparison M N p0 p1 q0 q1).baseChange (𝓞 K) ℂ _ _).trans
      ((originalIntegralCohomologyCoordinate q0 q1 N.d).trans
        (cohomologyExteriorTransport eN₀ eN₁)) =
    (originalIntegralCohomologyCoordinate p0 p1 M.d).trans
      (cohomologyExteriorTransport eM₀ eM₁) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ :=
    (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p0)
  letI : InnerProductSpace.Core ℂ V₁ :=
    (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p1)
  letI : InnerProductSpace.Core ℂ W₀ :=
    (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q0)
  letI : InnerProductSpace.Core ℂ W₁ :=
    (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q1)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : NormedAddCommGroup W₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := W₀)
  letI : NormedAddCommGroup W₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := W₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ W₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ W₁ := InnerProductSpace.ofCore _
  let f := projectiveModel_comparison M N
  let hf := projectiveModel_comparison_isQuasiIso M N
  let fC := originalComplexConeHom (K := K) f
  let hfC := originalComplexConeHom_isQuasiIso (R := 𝓞 K) (K := K) f hf
  let f0 := LinearEquiv.ofBijective fC.H0map hfC.1
  let f1 := LinearEquiv.ofBijective fC.H1map hfC.2
  have hpoint : (cohomologyExteriorTransport f0 f1).trans
      (cohomologyExteriorTransport eN₀ eN₁) =
      cohomologyExteriorTransport eM₀ eM₁ := by
    let a := Module.finBasis ℂ (TwoTermH0 (complexDifferential (K := K) M.d))
    let b := Module.finBasis ℂ (TwoTermH1 (complexDifferential (K := K) M.d))
    apply LinearEquiv.ext
    intro x
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT scalar ORIGINAL_EXTENSIONALITY_GOAL_PRESERVED"
      err.flush
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT vector H0_BASIS_BEGIN"
      err.flush
    have h0 : (a.map f0).map eN₀ = a.map eM₀ := by
      apply Basis.eq_of_apply_eq
      intro i
      exact originalRRFiniteModelPointH0_comparison C L hL M N σ (a i)
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT vector H0_BASIS_RETURNED; H1_BASIS_BEGIN"
      err.flush
    have h1 : (b.map f1).map eN₁ = b.map eM₁ := by
      apply Basis.eq_of_apply_eq
      intro i
      exact originalRRFiniteModelPointH1_comparison C L hL M N σ (b i)
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT vector H1_BASIS_RETURNED; ORIGINAL_INNER_TRANSPORT_BEGIN"
      err.flush
    have hvectorInner := topLineVector_transport a b f0 f1
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT vector ORIGINAL_INNER_TRANSPORT_RETURNED; FIXED_OUTER_LIFT_BEGIN"
      err.flush
    have hvectorInnerLift := congrArg
      (cohomologyExteriorTransport eN₀ eN₁) hvectorInner
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT vector FIXED_OUTER_LIFT_RETURNED; ORIGINAL_OUTER_TRANSPORT_BEGIN"
      err.flush
    have hvectorOuter := topLineVector_transport (a.map f0) (b.map f1) eN₀ eN₁
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT vector ORIGINAL_OUTER_TRANSPORT_RETURNED; EXISTING_BASIS_EQUALITIES_BEGIN"
      err.flush
    have hvectorBases := congrArg₂ (fun aa bb => topLineVector aa bb) h0 h1
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT vector EXISTING_BASIS_EQUALITIES_RETURNED; ORIGINAL_TARGET_TRANSPORT_BEGIN"
      err.flush
    have hvectorTarget := topLineVector_transport a b eM₀ eM₁
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT vector ORIGINAL_TARGET_TRANSPORT_RETURNED; EXACT_VECTOR_PASTE_BEGIN"
      err.flush
    have hvector := hvectorInnerLift.trans
      (hvectorOuter.trans (hvectorBases.trans hvectorTarget.symm))
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT vector EXACT_VECTOR_PASTE_RETURNED"
      err.flush
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT scalar SPAN_APPLICATION_BEGIN"
      err.flush
    have hspan := topLineVector_spans a b x
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT scalar SPAN_APPLICATION_RETURNED; LEFT_SPAN_LIFT_BEGIN"
      err.flush
    have hleftSpan := congrArg
      ((cohomologyExteriorTransport f0 f1).trans
        (cohomologyExteriorTransport eN₀ eN₁)) hspan
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT scalar LEFT_SPAN_LIFT_RETURNED; LEFT_MAP_SMUL_BEGIN"
      err.flush
    have hleftSmul := LinearEquiv.map_smul
      ((cohomologyExteriorTransport f0 f1).trans
        (cohomologyExteriorTransport eN₀ eN₁))
      (topLineCoordinate a b x) (topLineVector a b)
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT scalar LEFT_MAP_SMUL_RETURNED; FIXED_SCALAR_LIFT_BEGIN"
      err.flush
    have hscaled := congrArg
      (fun y : pointLambda C σ (ArithCoh.Archimedean.complexLine C σ L) =>
        (topLineCoordinate a b x) • y) hvector
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT scalar FIXED_SCALAR_LIFT_RETURNED; RIGHT_MAP_SMUL_BEGIN"
      err.flush
    have hrightSmul := LinearEquiv.map_smul
      (cohomologyExteriorTransport eM₀ eM₁)
      (topLineCoordinate a b x) (topLineVector a b)
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT scalar RIGHT_MAP_SMUL_RETURNED; RIGHT_SPAN_LIFT_BEGIN"
      err.flush
    have hrightSpan := congrArg (cohomologyExteriorTransport eM₀ eM₁) hspan
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT scalar RIGHT_SPAN_LIFT_RETURNED; EXACT_SCALAR_PASTE_BEGIN"
      err.flush
    exact hleftSpan.symm.trans
      (hleftSmul.trans (hscaled.trans (hrightSmul.symm.trans hrightSpan)))
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "MODEL_POINT scalar EXACT_SCALAR_PASTE_RETURNED"
      err.flush
  have htransport := originalTwoTermTransport_topCohomology p0 p1 q0 q1 f hf
  change ((twoTermDetTransport p0 p1 q0 q1 f hf).baseChange (𝓞 K) ℂ _ _).trans
    ((originalIntegralCohomologyCoordinate q0 q1 N.d).trans
      (cohomologyExteriorTransport eN₀ eN₁)) = _
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT first ASSOCIATIVITY_LEFT_BEGIN"
    err.flush
  have hleft := (LinearEquiv.trans_assoc
    ((twoTermDetTransport p0 p1 q0 q1 f hf).baseChange (𝓞 K) ℂ _ _)
    (originalIntegralCohomologyCoordinate q0 q1 N.d)
    (cohomologyExteriorTransport eN₀ eN₁)).symm
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT first ASSOCIATIVITY_LEFT_RETURNED; TRANSPORT_LIFT_BEGIN"
    err.flush
  have htransportPoint := congrArg
    (fun F : (ℂ ⊗[𝓞 K] LambdaLine p0.lattice p1.lattice) ≃ₗ[ℂ]
        CohomologyLine (TwoTermH0 (complexDifferential (K := K) N.d))
          (TwoTermH1 (complexDifferential (K := K) N.d)) =>
      F.trans (cohomologyExteriorTransport eN₀ eN₁)) htransport
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT first TRANSPORT_LIFT_RETURNED; ASSOCIATIVITY_RIGHT_BEGIN"
    err.flush
  have hright := LinearEquiv.trans_assoc
    (originalIntegralCohomologyCoordinate p0 p1 M.d)
    (cohomologyExteriorTransport f0 f1)
    (cohomologyExteriorTransport eN₀ eN₁)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT first ASSOCIATIVITY_RIGHT_RETURNED; POINT_LIFT_BEGIN"
    err.flush
  have hpointIntegral := congrArg
    (fun F : CohomologyLine (TwoTermH0 (complexDifferential (K := K) M.d))
        (TwoTermH1 (complexDifferential (K := K) M.d)) ≃ₗ[ℂ]
        pointLambda C σ (ArithCoh.Archimedean.complexLine C σ L) =>
      (originalIntegralCohomologyCoordinate p0 p1 M.d).trans F) hpoint
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT first POINT_LIFT_RETURNED; EXACT_PASTE_BEGIN"
    err.flush
  exact hleft.trans (htransportPoint.trans (hright.trans hpointIntegral))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT first EXACT_PASTE_RETURNED"
    err.flush

#eval do
  let err ← IO.getStderr
  err.putStrLn "MODEL_POINT first POST_DECLARATION_COMMAND"
  err.flush

end SameTruncation

section CanonicalTarget
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (σ : K →+* ℂ)
variable (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
  (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "N" => commonCechFiniteModel C₀ L hL
local notation "q₀" => integralDeterminantData (𝓞 K) K (N).P0
local notation "q₁" => integralDeterminantData (𝓞 K) K (N).P1
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) M.P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) M.P1
local notation "W₀" => complexTerm (R := 𝓞 K) (K := K) (N).P0
local notation "W₁" => complexTerm (R := 𝓞 K) (K := K) (N).P1
/-- Specialization to the already fixed canonical original point lambda.
This is precisely the independent-middle comparison in arithmetic insertion. -/
theorem originalModelDeterminantComparison_canonical_point :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ :=
      (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p0)
    letI : InnerProductSpace.Core ℂ V₁ :=
      (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p1)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : InnerProductSpace.Core ℂ W₀ :=
      (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q₀)
    letI : InnerProductSpace.Core ℂ W₁ :=
      (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q₁)
    letI : NormedAddCommGroup W₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := W₀)
    letI : NormedAddCommGroup W₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := W₁)
    letI : InnerProductSpace ℂ W₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ W₁ := InnerProductSpace.ofCore _
    ((modelDeterminantComparison M N p0 p1 q₀ q₁).baseChange (𝓞 K) ℂ _ _).trans
      (originalArithmeticPointLambdaEquiv C L hL σ) =
    (originalIntegralCohomologyCoordinate p0 p1 M.d).trans
      (cohomologyExteriorTransport
        (originalRRFiniteModelPointH0 C₀ L hL M σ)
        (originalRRFiniteModelPointH1 C₀ L hL M σ)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ :=
    (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p0)
  letI : InnerProductSpace.Core ℂ V₁ :=
    (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis p1)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : InnerProductSpace.Core ℂ W₀ :=
    (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q₀)
  letI : InnerProductSpace.Core ℂ W₁ :=
    (modelPointCore% originalFiniteCoordinateCore) (complexTermBasis q₁)
  letI : NormedAddCommGroup W₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := W₀)
  letI : NormedAddCommGroup W₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := W₁)
  letI : InnerProductSpace ℂ W₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ W₁ := InnerProductSpace.ofCore _
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT second COORDINATE_APPLICATION_BEGIN"
    err.flush
  have hcanonical := originalArithmeticPointLambdaEquiv_cohomologyCoordinate C L hL σ
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT second COORDINATE_APPLICATION_RETURNED; MODEL_LIFT_BEGIN"
    err.flush
  have hcanonicalLeft := congrArg
    (fun F : (ℂ ⊗[𝓞 K] LambdaLine (q₀).lattice (q₁).lattice) ≃ₗ[ℂ]
        pointLambda C₀ σ (ArithCoh.Archimedean.complexLine C₀ σ L) =>
      ((modelDeterminantComparison M N p0 p1 q₀ q₁).baseChange (𝓞 K) ℂ _ _).trans F)
    hcanonical
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT second MODEL_LIFT_RETURNED; ORIGINAL_COMPARISON_BEGIN"
    err.flush
  have hcomparison :=
    originalModelDeterminantComparison_point C₀ L hL M N σ p0 p1 q₀ q₁
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT second ORIGINAL_COMPARISON_RETURNED; EXACT_PASTE_BEGIN"
    err.flush
  exact hcanonicalLeft.trans hcomparison
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "MODEL_POINT second EXACT_PASTE_RETURNED"
    err.flush

#eval do
  let err ← IO.getStderr
  err.putStrLn "MODEL_POINT second POST_DECLARATION_COMMAND"
  err.flush

end CanonicalTarget
end ArithCoh.Faltings.RiemannRochConstruction
