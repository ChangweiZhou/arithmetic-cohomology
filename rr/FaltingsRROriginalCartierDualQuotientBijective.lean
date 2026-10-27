import FaltingsRROriginalCartierDualQuotientHR
import FaltingsRROriginalCartierDualQuotientQuasiIso

/-! PRIVATE SOURCE DRAFT, UNCOMPILED. Bijectivity of the SAME original
supported receiver follows from the two actual roof quasi-isomorphisms and
the existing original support H0 equivalence. No newly chosen map. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.DRR.Divisor ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration CochainComplex
open scoped TensorProduct nonZeroDivisors
local macro "dualQuotientPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hI" => E.cartier
local notation "hO" => locallyRankOne_unit C.X
local notation "SI" => arithmeticSerreTarget C I hI
local notation "c" => (C.codimension : ℤ)
local notation "a" => originalCartierDualTotalTruncationArrow C E.ι hI hO
local notation "Qpoly" => (dualQuotientPoint% originalPointCommonPolyData) C E σ
local notation "GQ" => (totG ℂ C.dimension Qpoly (allSlots Qpoly) (allSlots_ok Qpoly)).complex
local notation "rσ" => originalCartierTotalDualArrow C E σ
local notation "CD" => originalCartierTotalDualCone C E σ
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ι" => arithmeticComplexSupportInclusion C₀ σ E
local notation "S1" => insertionSequence ι (complexLine C₀ σ SI)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : PreservesFiniteLimits F :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "b" => originalCartierCommonDualRoofCoefficient C E σ
local notation "k" => originalCartierDualConeCoefficients C E σ

/-- Bijectivity of the unchanged original complex cone quotient receiver. -/
theorem originalCartierDualConeQuotientPointH0_bijective :
    Function.Bijective (originalCartierDualConeQuotientPointH0 C E σ) := by
  letI := originalCartierDualConeCoefficients_Hc C E σ
  letI := originalCartierDualTranslatedConeQuotient_quasiIso C E.ι hI hO
  haveI : QuasiIso ((BC).map
      (originalCartierDualTranslatedConeQuotient C E.ι hI hO)) :=
    inferInstance
  unfold originalCartierDualConeQuotientPointH0
    originalCartierDualTruncatedConeQuotientPointH0
  exact (originalCartierDualTranslatedQuotientPointH0 C E σ).bijective.comp
    ((asIso (homologyMap ((BC).map
      (originalCartierDualTranslatedConeQuotient C E.ι hI hO)) c)).toLinearEquiv.bijective.comp
      ((asIso (homologyMap k c)).symm.toLinearEquiv.bijective))

end ArithCoh.Faltings.RiemannRochConstruction
