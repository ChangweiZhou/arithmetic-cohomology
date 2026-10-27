import FaltingsRROriginalCartierDualTranslatedQuotientHR
import FaltingsRROriginalCartierDualCoefficientCone

/-! PRIVATE SOURCE / UNCOMPILED; all referenced local source owners are present.
The map below is the ORIGINAL geometric right quotient, pulled back only
through the proven actual left-roof/coefficient homology isomorphism. Its
seqG formula is a theorem, not its definition. No compatibility premise,
trace scalar, residue basis choice, or additional geometric hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "b" => originalCartierCommonDualRoofCoefficient C E σ
local notation "k" => originalCartierDualConeCoefficients C E σ

/-- The literal complex cone H0 receiver into the original supported row. -/
def originalCartierDualConeQuotientPointH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (CD).homology c →ₗ[ℂ] HR φ (S1).X₃ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierDualConeCoefficients_Hc C E σ
  exact (originalCartierDualTruncatedConeQuotientPointH0 C E σ).comp
    (inv (homologyMap k c)).hom

/-- Retaining the original left/right roof, before any residue evaluation. -/
theorem originalCartierDualConeQuotientPointH0_original
    (x : ((BC).obj (mappingCone a)).homology c) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierDualConeQuotientPointH0 C E σ (homologyMap k c x) =
      originalCartierDualTruncatedConeQuotientPointH0 C E σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierDualConeCoefficients_Hc C E σ
  unfold originalCartierDualConeQuotientPointH0
  simp only [LinearMap.comp_apply,← ModuleCat.comp_apply,IsIso.hom_inv_id,ModuleCat.id_apply]

/-- The SAME original cone second summand is exactly seqG of the SAME
original inverse-finite-model H0 receiver. This is the needed second-row
application, not an abstract chosen-map assertion. -/
theorem originalCartierDualConeQuotientPointH0_inr
    (y : (GQ).homology c) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierDualConeQuotientPointH0 C E σ
      (homologyMap (mappingCone.inr rσ) c y) =
    PointPair.seqG φ S1 0 (originalCartierCommonDualTotalPointH0 C E σ y) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : QuasiIsoAt b c := by
    letI := arithmeticCommonTwistSerreRoofLeft_quasiIso C I O hI hO
      (immersionIdealInclusion E.ι)
    letI := originalCartierCommonDualCoefficients_H0 C E σ
    exact inferInstanceAs (QuasiIsoAt (_ ≫ _) c)
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap b c)).1 inferInstance y
  have hinr : homologyMap k c (homologyMap ((BC).map (mappingCone.inr a)) c x) =
      homologyMap (mappingCone.inr rσ) c (homologyMap b c x) := by
    rw [← ModuleCat.comp_apply,← homologyMap_comp,
      originalCartierDualConeCoefficients_inr,homologyMap_comp,ModuleCat.comp_apply]
  rw [← hinr,originalCartierDualConeQuotientPointH0_original,
    originalCartierDualTruncatedConeQuotientPointH0_inr]
  apply congrArg (PointPair.seqG φ S1 0)
  exact (LinearMap.congr_fun
    (originalCartierCommonDualTotalPointH0_augmentation C E σ) x).symm

end ArithCoh.Faltings.RiemannRochConstruction
