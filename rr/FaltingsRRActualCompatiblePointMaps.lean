import FaltingsOriginalProjectionSquareContinuation
import FaltingsRRActualCompatibleProductCohomology
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsRRActualCompatibleDoubleReadbacks
import FaltingsRRActualArithmeticQuotientPoint
import FaltingsRRActualFinitePointCohomology
import FaltingsRROriginalRetainedTransportCore

/-! CHECKED current490; four-name fatal union audit current491 passed. The four arrows are the SAME original
geometric inclusion, restriction, Ext connecting map and H1 inclusion.
The finite-to-arithmetic squares use the actual augmentation and smart
Snake lift. The arithmetic-to-point squares use the original δ/H0 owners.
There is no assumed square, replacement point row, or H1 vanishing premise. -/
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
local macro "compatiblePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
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

#eval IO.eprintln "HORIZONTAL_POINT_ROW before originalCompatiblePointH0Left"

/-- Original finite H0, original base change, then actual κ0. -/
def originalCompatiblePointH0Left :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH0 d ≃ₗ[ℂ] HR φ (insertionSequence ι L).X₁ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact
    (originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve A₀ hA M σ).trans
      (LinearEquiv.ofBijective (cohomologyLinearMap φ κ 0)
        (arithmeticOriginalKernelCohomology_bijective C.toProjectiveFlatRelativeCurve σ E N hN).1)

#eval IO.eprintln "HORIZONTAL_POINT_ROW before originalCompatiblePointH1Left"

/-- Original FULL finite H1, original base change, then actual κ1. -/
def originalCompatiblePointH1Left :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH1 d ≃ₗ[ℂ] HR φ (insertionSequence ι L).X₁ 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact
    (originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve A₀ hA M σ).trans
      (LinearEquiv.ofBijective (cohomologyLinearMap φ κ 1)
        (arithmeticOriginalKernelCohomology_bijective C.toProjectiveFlatRelativeCurve σ E N hN).2)

#eval IO.eprintln "HORIZONTAL_POINT_ROW before originalCompatiblePointH0Middle"

/-- The product cochain coordinate followed by the actual compatible
middle augmentation. No independent middle-model comparison occurs here. -/
def originalCompatiblePointH0Middle :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Module.Projective (𝓞 K) Q₀ :=
      curveInsertionQuotientH0_projective C.toProjectiveFlatRelativeCurve E N hN
    TwoTermH0 ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (ExtensionModel.finiteExtension T M))) ≃ₗ[ℂ] HR φ (insertionSequence ι L).X₂ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Projective (𝓞 K) Q₀ :=
    curveInsertionQuotientH0_projective C.toProjectiveFlatRelativeCurve E N hN
  exact
    (originalCompatibleProductH0 T M).trans (originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve N hN B₀ σ)

#eval IO.eprintln "HORIZONTAL_POINT_ROW before originalCompatiblePointH1Middle"

def originalCompatiblePointH1Middle :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Module.Projective (𝓞 K) Q₀ :=
      curveInsertionQuotientH0_projective C.toProjectiveFlatRelativeCurve E N hN
    TwoTermH1 ((complexDifferential (K := K) M.d).coprod
    (complexDifferential (K := K) (ExtensionModel.finiteExtension T M))) ≃ₗ[ℂ] HR φ (insertionSequence ι L).X₂ 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Projective (𝓞 K) Q₀ :=
    curveInsertionQuotientH0_projective C.toProjectiveFlatRelativeCurve E N hN
  exact
    (originalCompatibleProductH1 T M).trans (originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve N hN B₀ σ)

end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "POINT_ROW FOUR MAPS DECLARATIONS RETURNED"
