import FaltingsRROriginalCartierPrimalSmartBoundary
import FaltingsRROriginalCartierPrimalCoefficientCone
import FaltingsRROriginalCartierConeHRAdjoint
import FaltingsOriginalKappaLambdaAssembly
import FaltingsRRActualAdjunctionOuterTraceRows

/-! SOURCE ONLY / UNCOMPILED. Apply the original arithmetic-to-complex
connecting square to the ACTUAL augmented Cartier cone. The arithmetic
minus-first boundary is the one proved by the existing smart Snake formula.
All scalar extension maps below act on that fixed cycle module. No new
cohomology model, trace normalization, or connecting-square premise occurs. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SheafCoh
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration CochainComplex
open scoped TensorProduct nonZeroDivisors
local macro "primalPointSmart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierPrimalSmartBoundary
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "primalPointConnecting%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalKappaLambdaAssembly
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalConnectingSquare)
local macro "primalPointOuter%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualAdjunctionOuterTraceRows
    `ArithCoh.Faltings.RiemannRochConstruction.originalAdjunctionScalarKernel_inv_inclusion)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "I" => immersionIdealSheaf E.ι
local notation "A" => twistDown E.ι O
local notation "hA" => locallyRankOne_twistDown E.ι O E.cartier hO
local notation "Q" => restrictQuot E.ι O
local notation "CPR" => mappingCone (originalCartierPrimalTotalArrow C E.ι E.cartier)
local notation "Z" => LinearMap.ker ((CPR).d 0 1).hom
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ι" => arithmeticComplexSupportInclusion C₀ σ E
local notation "L" => complexLine C₀ σ O
local notation "S0" => insertionSequence ι L
local notation "κ" => arithmeticOriginalKernelSheafMap C₀ σ E O
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ σ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app O) :=
  closedImmersion_unit_epi E.ι O hO
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L) :=
  closedImmersion_unit_epi ι L (complexLine_locallyRankOne C₀ σ O hO)
local notation "hs0" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L)

/-- The original arithmetic boundary HR class, with full H1 retained. -/
def originalCartierPrimalCycleArithmeticH1 : Z →ₗ[R] HR (baseHom C.f) A 1 :=
  (commonCechTruncationH1 C₀ A hA).toLinearMap.comp
    (((LinearMap.range (commonCechTruncation C₀ A)).mkQ).comp
      (originalCartierPrimalConeKernelSmart C E))

/-- The original arithmetic quotient HR class of the SAME cone cycle. -/
def originalCartierPrimalCycleArithmeticH0 : Z →ₗ[R] HR (baseHom C.f) Q 0 :=
  (commonCechTruncationH0 C₀ Q).toLinearMap.comp
    (originalCartierPrimalConeQuotientSmart C E)

/-- Actual point quotient of scalar-extended original cone cycles. -/
def originalCartierPrimalTensorCyclesPointH0 :
    (ℂ ⊗[R] Z) →ₗ[ℂ] HR φ (S0).X₃ 0 :=
  (arithmeticOriginalQuotientH0 C₀ σ E O hO).toLinearMap.comp
    ((originalCartierPrimalCycleArithmeticH0 C E).baseChange ℂ)

/-- Same minus-first boundary, before the actual original κ1 map. -/
def originalCartierPrimalTensorCyclesPointH1 :
    (ℂ ⊗[R] Z) →ₗ[ℂ] HR φ (complexLine C₀ σ A) 1 :=
  (arithmeticPointH1 C₀ σ A hA).toLinearMap.comp
    ((originalCartierPrimalCycleArithmeticH1 C E).baseChange ℂ)

/-- The scalar-extension connecting square is proved on the ORIGINAL
arithmetic cone generators and extended linearly. -/
theorem originalCartierPrimalTensorCycles_pointConnecting (x : ℂ ⊗[R] Z) :
    PointPair.seqδ φ S0 hs0 (originalCartierPrimalTensorCyclesPointH0 C E σ x) =
      cohomologyLinearMap φ κ 1 (originalCartierPrimalTensorCyclesPointH1 C E σ x) := by
  have h := LinearMap.congr_fun (primalPointConnecting% C₀ σ E O hO)
    (((originalCartierPrimalCycleArithmeticH0 C E).baseChange ℂ) x)
  change PointPair.seqδ φ S0 hs0 (originalCartierPrimalTensorCyclesPointH0 C E σ x) =
    cohomologyLinearMap φ κ 1 (arithmeticPointH1 C₀ σ A hA
      (((originalImageConnecting C₀ E O hO).baseChange ℂ)
        (((originalCartierPrimalCycleArithmeticH0 C E).baseChange ℂ) x))) at h
  rw [h]
  congr 2
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    simp only [LinearMap.baseChange_tmul]
    exact congrArg (fun a => z ⊗ₜ[R] a)
      (originalCartierPrimalCone_arithmeticConnecting C E x).symm

/-- The fixed scalar kernel iso used by the adjunction coefficient is the
same canonical unit-kernel iso. Equality follows by the ORIGINAL mono,
not by selecting an isomorphism to normalize a determinant. -/
theorem originalCartierScalarKernelIso_eq :
    originalAdjunctionScalarKernelIso C E hO = twistDownUnitIso E.ι := by
  apply Iso.ext
  apply (cancel_mono (immersionIdealInclusion E.ι)).1
  have h := primalPointOuter% C E
  calc
    (originalAdjunctionScalarKernelIso C E hO).hom ≫ immersionIdealInclusion E.ι =
        (insertionSequence E.ι O).f := by
      rw [← h]
      simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
    _ = (twistDownUnitIso E.ι).hom ≫ immersionIdealInclusion E.ι :=
      (twistDownUnitIso_comp_inclusion E.ι).symm

/-- The SAME original ideal-line boundary, ready for the official PA1. -/
def originalCartierPrimalTensorCyclesIdealH1 :
    (ℂ ⊗[R] Z) →ₗ[ℂ] HR φ (complexLine C₀ σ I) 1 :=
  (cohomologyEquiv φ ((PB).mapIso (twistDownUnitIso E.ι)) 1).toLinearMap.comp
    (originalCartierPrimalTensorCyclesPointH1 C E σ)

/-- There is no new sign in the unshifted primal boundary. The fixed
adjunction kernel coordinate is spelled out rather than hidden in PA1. -/
theorem originalCartierPrimalTensorCycles_pointConnecting_ideal
    (x : ℂ ⊗[R] Z) :
    cohomologyLinearMap φ κ 1
      (cohomologyEquiv φ ((PB).mapIso (originalAdjunctionScalarKernelIso C E hO).symm) 1
        (originalCartierPrimalTensorCyclesIdealH1 C E σ x)) =
      PointPair.seqδ φ S0 hs0 (originalCartierPrimalTensorCyclesPointH0 C E σ x) := by
  rw [← originalCartierPrimalTensorCycles_pointConnecting]
  congr 1
  rw [originalCartierScalarKernelIso_eq]
  change (cohomologyEquiv φ ((PB).mapIso (twistDownUnitIso E.ι)) 1).symm
    ((cohomologyEquiv φ ((PB).mapIso (twistDownUnitIso E.ι)) 1)
      (originalCartierPrimalTensorCyclesPointH1 C E σ x)) = _
  exact LinearEquiv.symm_apply_apply _ _
end ArithCoh.Faltings.RiemannRochConstruction
