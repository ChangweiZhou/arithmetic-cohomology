import FaltingsRRActualCompatiblePointMaps
import FaltingsOriginalProjectionSquareContinuation
import FaltingsRRActualCompatibleProductCohomology
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsRRActualCompatibleDoubleReadbacks
import FaltingsRRActualArithmeticQuotientPoint
import FaltingsRRActualFinitePointCohomology
import FaltingsRROriginalRetainedTransportCore

/-! Accepted originalCompatiblePointLeft_transport mathematical prefix (runs539/540).
Only left transport is supplied here, not the complete four-arrow point row.
See the accompanying README and provenance for the qualified writer/audit boundary. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open ArithCoh.DRR.ComplexComparison ArithCoh.FiniteHermitian
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration
local elab "compatiblePoint%" n:ident : term => do
  let env ← Lean.getEnv
  let name := `ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange name
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else name)) none
local macro "compatibleInclusion%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "compatibleProjection%" : term =>
  return Lean.mkIdent
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjectionSquare
local macro "compatibleConnecting%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalKappaLambdaAssembly
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalConnectingSquare)
local macro "compatibleTransportTrans%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalRetainedTransportCore
    `ArithCoh.Faltings.RiemannRochConstruction.retainedCohomologyTransport_trans)
namespace ArithCoh.Faltings.RiemannRochConstruction
open OriginalCompatibleExtension
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (M : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (twistDown E.ι N)))
  (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
local notation "A₀" => twistDown E.ι N
local notation "hA" => locallyRankOne_twistDown E.ι N E.cartier hN
local notation "Q₀" => TwoTermH0 (commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N))
local instance : AddCommGroup Q₀ := Submodule.addCommGroup _
local instance : Module (𝓞 K) Q₀ := Submodule.module _
local instance (F : C.X.Modules) : AddCommGroup
    (TwoTermH1 (commonCechTruncation C.toProjectiveFlatRelativeCurve F)) :=
  Submodule.Quotient.addCommGroup _
local instance (F : C.X.Modules) : Module (𝓞 K)
    (TwoTermH1 (commonCechTruncation C.toProjectiveFlatRelativeCurve F)) :=
  Submodule.Quotient.module _
local notation "T" => curveInsertionExact C.toProjectiveFlatRelativeCurve E N hN
local notation "B₀" => curveInsertionMiddleModel C.toProjectiveFlatRelativeCurve E N hN M
local notation "d" => complexDifferential (K := K) M.d
local notation "e" => complexDifferential (K := K) (ExtensionModel.finiteExtension T M)
local notation "D" => complexDifferential (K := K) (ExtensionModel.differential T M)
local notation "φ" => baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
local notation "ι" => arithmeticComplexSupportInclusion C.toProjectiveFlatRelativeCurve σ E
local notation "L" => complexLine C.toProjectiveFlatRelativeCurve σ N
local notation "S" => insertionSequence ι L
local notation "κ" => arithmeticOriginalKernelSheafMap C.toProjectiveFlatRelativeCurve σ E N
set_option quotPrecheck false in
local notation "hS" => kernelSequence_shortExact ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L)

#eval IO.eprintln "HORIZONTAL_POINT_ROW before originalCompatiblePointLeft_transport"

/-- These are literally the fixed left point maps followed by original κ,
so exterior composition uses the already fixed kernel determinant map. -/
theorem originalCompatiblePointLeft_transport :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cohomologyExteriorTransport (originalCompatiblePointH0Left C E N hN M σ)
      (originalCompatiblePointH1Left C E N hN M σ) =
      (cohomologyExteriorTransport (originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve A₀ hA M σ)
        (originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve A₀ hA M σ)).trans
        (arithmeticOriginalKernelPointLambdaEquiv C.toProjectiveFlatRelativeCurve σ E N hN) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "POINT_ROW LEFT TRANSPORT BODY ENTERED"
    err.flush
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "POINT_ROW LEFT TRANSPORT FOUR ORIGINAL EQUIVALENCES APPLICATION BEGIN"
    err.flush
  exact compatibleTransportTrans%
    (originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve A₀ hA M σ)
    (originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve A₀ hA M σ)
    (LinearEquiv.ofBijective (cohomologyLinearMap φ κ 0)
      (arithmeticOriginalKernelCohomology_bijective C.toProjectiveFlatRelativeCurve σ E N hN).1)
    (LinearEquiv.ofBijective (cohomologyLinearMap φ κ 1)
      (arithmeticOriginalKernelCohomology_bijective C.toProjectiveFlatRelativeCurve σ E N hN).2)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "POINT_ROW LEFT TRANSPORT EXACT TACTIC RETURNED"
    err.flush

end ArithCoh.Faltings.RiemannRochConstruction
