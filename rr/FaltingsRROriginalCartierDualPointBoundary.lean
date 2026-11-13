import FaltingsRROriginalCartierDualSmartBoundary
import FaltingsRROriginalCartierDualCoefficientCone
import FaltingsRROriginalCartierConeHRAdjoint
import FaltingsOriginalKappaLambdaAssembly
import FaltingsRRActualAdjunctionDeterminant

/-! SOURCE ONLY / UNCOMPILED. Apply the original arithmetic-to-complex
connecting square to the ACTUAL translated dual Cartier cone. The arithmetic
minus-first boundary is the one proved by the existing smart Snake formula.
All scalar extension maps below act on that fixed cycle module. No new
cohomology model, trace normalization, or connecting-square premise occurs. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SheafCoh
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration CochainComplex
open scoped TensorProduct nonZeroDivisors
local macro "dualPointSmart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierDualSmartBoundary
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "dualPointConnecting%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalKappaLambdaAssembly
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalConnectingSquare)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "I" => immersionIdealSheaf E.ι
local notation "SI" => arithmeticSerreTarget C I E.cartier
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I E.cartier
local notation "SO" => arithmeticSerreTarget C O hO
local notation "A" => twistDown E.ι SI
local notation "hA" => locallyRankOne_twistDown E.ι SI E.cartier hSI
local notation "Q" => restrictQuot E.ι SI
local notation "CPR" => mappingCone (originalCartierDualTotalTruncationArrow C E.ι E.cartier hO)
local notation "c" => (C.codimension : ℤ)
local notation "Z" => LinearMap.ker ((CPR).d c (c+1)).hom
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ι" => arithmeticComplexSupportInclusion C₀ σ E
local notation "L" => complexLine C₀ σ SI
local notation "S0" => insertionSequence ι L
local notation "κ" => arithmeticOriginalKernelSheafMap C₀ σ E SI
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ σ)
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app SI) :=
  closedImmersion_unit_epi E.ι SI hSI
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L) :=
  closedImmersion_unit_epi ι L (complexLine_locallyRankOne C₀ σ SI hSI)
local notation "hs0" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L)

/-- The original arithmetic boundary HR class, with full H1 retained. -/
def originalCartierDualCycleArithmeticH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Z →ₗ[R] HR (baseHom C.f) A 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (commonCechTruncationH1 C₀ A hA).toLinearMap.comp
    (((LinearMap.range (commonCechTruncation C₀ A)).mkQ).comp
      (originalCartierDualConeKernelSmart C E))

/-- The original arithmetic quotient HR class of the SAME cone cycle. -/
def originalCartierDualCycleArithmeticH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Z →ₗ[R] HR (baseHom C.f) Q 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (commonCechTruncationH0 C₀ Q).toLinearMap.comp
    (originalCartierDualConeQuotientSmart C E)

/-- Actual point quotient of scalar-extended original cone cycles. -/
def originalCartierDualTensorCyclesPointH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[R] Z) →ₗ[ℂ] HR φ (S0).X₃ 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (arithmeticOriginalQuotientH0 C₀ σ E SI hSI).toLinearMap.comp
    ((originalCartierDualCycleArithmeticH0 C E).baseChange ℂ)

/-- Same minus-first boundary, before the actual original κ1 map. -/
def originalCartierDualTensorCyclesPointH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[R] Z) →ₗ[ℂ] HR φ (complexLine C₀ σ A) 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (arithmeticPointH1 C₀ σ A hA).toLinearMap.comp
    ((originalCartierDualCycleArithmeticH1 C E).baseChange ℂ)

/-- The scalar-extension connecting square is proved on the ORIGINAL
arithmetic cone generators and extended linearly. -/
theorem originalCartierDualTensorCycles_pointConnecting (x : ℂ ⊗[R] Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    PointPair.seqδ φ S0 hs0 (originalCartierDualTensorCyclesPointH0 C E σ x) =
      cohomologyLinearMap φ κ 1 (originalCartierDualTensorCyclesPointH1 C E σ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := LinearMap.congr_fun (dualPointConnecting% C₀ σ E SI hSI)
    (((originalCartierDualCycleArithmeticH0 C E).baseChange ℂ) x)
  change PointPair.seqδ φ S0 hs0 (originalCartierDualTensorCyclesPointH0 C E σ x) =
    cohomologyLinearMap φ κ 1 (arithmeticPointH1 C₀ σ A hA
      (((originalImageConnecting C₀ E SI hSI).baseChange ℂ)
        (((originalCartierDualCycleArithmeticH0 C E).baseChange ℂ) x))) at h
  rw [h]
  congr 2
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    simp only [LinearMap.baseChange_tmul]
    exact congrArg (fun a => z ⊗ₜ[R] a)
      (originalCartierDualCone_arithmeticConnecting C E x).symm

/-- The official SO-to-SI-kernel point map used in the original adjunction
pairing. Its first factor is the original S6 ideal kernel factor. -/
def originalCartierDualPointKernel1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    HR φ (complexLine C₀ σ SO) 1 ≃ₗ[ℂ] HR φ (S0).X₁ 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cohomologyEquiv φ ((PB).mapIso (originalAdjunctionDualKernelIso C E hO)) 1).trans
    (LinearEquiv.ofBijective (cohomologyLinearMap φ κ 1)
      (arithmeticOriginalKernelCohomology_bijective C₀ σ E SI hSI).2)

/-- The SAME actual minus-first boundary in the original unit dual line. -/
def originalCartierDualTensorCyclesUnitH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[R] Z) →ₗ[ℂ] HR φ (complexLine C₀ σ SO) 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cohomologyEquiv φ ((PB).mapIso (originalAdjunctionDualKernelIso C E hO).symm) 1).toLinearMap.comp
    (originalCartierDualTensorCyclesPointH1 C E σ)

/-- No additional cone or translation sign: the exact minus-first
representative maps through the ORIGINAL SO kernel factor to seqδ. -/
theorem originalCartierDualTensorCycles_pointConnecting_unit
    (x : ℂ ⊗[R] Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierDualPointKernel1 C E σ
      (originalCartierDualTensorCyclesUnitH1 C E σ x) =
    PointPair.seqδ φ S0 hs0 (originalCartierDualTensorCyclesPointH0 C E σ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalCartierDualTensorCycles_pointConnecting]
  change cohomologyLinearMap φ κ 1
    ((cohomologyEquiv φ ((PB).mapIso (originalAdjunctionDualKernelIso C E hO)) 1)
      ((cohomologyEquiv φ ((PB).mapIso (originalAdjunctionDualKernelIso C E hO)) 1).symm
        (originalCartierDualTensorCyclesPointH1 C E σ x))) = _
  rw [LinearEquiv.apply_symm_apply]

end ArithCoh.Faltings.RiemannRochConstruction
