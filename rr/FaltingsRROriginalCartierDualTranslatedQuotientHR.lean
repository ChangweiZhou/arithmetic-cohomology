import FaltingsRROriginalCartierCommonDualH0Augmentation
import FaltingsOriginalProjectionSquare

/-! PRIVATE SOURCE / UNCOMPILED. The ORIGINAL translated supported quotient
has its original arithmetic quotient H0 and actual complex restriction-map
readback. The quotient is the right roof followed by the actual row map,
not a cohomology map defined to force seqG. -/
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
local macro "dualQuotientProjection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjectionSquare)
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
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I hI
local notation "Q" => restrictQuot E.ι SI
local notation "c" => (C.codimension : ℤ)
local notation "T" => originalCartierDualTranslatedRow C E.ι hI hO
local notation "a" => originalCartierDualTotalTruncationArrow C E.ι hI hO
local notation "Z" => serreCechTotal R C.dimension
  (arithmeticCommonTwistSerreTruncation C I O hI hO (immersionIdealInclusion E.ι))
local notation "r" => arithmeticCommonTwistSerreRoofRight C I O hI hO
  (immersionIdealInclusion E.ι)
local notation "q" => originalCartierDualTranslatedConeQuotient C E.ι hI hO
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
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- The actual support H0, with the fixed arithmetic base-change map. -/
def originalCartierDualTranslatedQuotientPointH0 :
    ((BC).obj (T).X₃).homology c ≃ₗ[ℂ] HR φ (S1).X₃ 0 :=
  (originalCartierTranslatedArithmeticH0 C σ Q).trans
    (arithmeticOriginalQuotientH0 C₀ σ E SI hSI)

/-- The literal translated row projection is the original seqG. -/
theorem originalCartierDualTranslatedQuotientPointH0_restriction
    (x : ((BC).obj (T).X₂).homology c) :
    originalCartierDualTranslatedQuotientPointH0 C E σ
      (homologyMap ((BC).map (T).g) c x) =
    PointPair.seqG φ S1 0 (originalCartierCommonTranslatedPointH0 C E σ x) := by
  unfold originalCartierDualTranslatedQuotientPointH0 originalCartierCommonTranslatedPointH0
  simp only [LinearEquiv.trans_apply]
  rw [originalCartierTranslatedArithmeticH0_naturality C σ
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app SI)]
  exact (LinearMap.congr_fun (dualQuotientProjection% C₀ σ E SI hSI)
    (originalCartierTranslatedArithmeticH0 C σ SI x)).symm

/-- Original right cone roof, original quotient, then original support H0. -/
def originalCartierDualTruncatedConeQuotientPointH0 :
    ((BC).obj (mappingCone a)).homology c →ₗ[ℂ] HR φ (S1).X₃ 0 :=
  (originalCartierDualTranslatedQuotientPointH0 C E σ).toLinearMap.comp
    (homologyMap ((BC).map q) c).hom

/-- The second-summand readback uses the SAME common geometric right roof;
no relation to seqG was built into the quotient definition. -/
theorem originalCartierDualTruncatedConeQuotientPointH0_inr
    (y : ((BC).obj Z).homology c) :
    originalCartierDualTruncatedConeQuotientPointH0 C E σ
      (homologyMap ((BC).map (mappingCone.inr a)) c y) =
    PointPair.seqG φ S1 0
      (originalCartierCommonTranslatedPointH0 C E σ
        (homologyMap ((BC).map r) c y)) := by
  unfold originalCartierDualTruncatedConeQuotientPointH0
  simp only [LinearMap.comp_apply]
  rw [← ModuleCat.comp_apply,← homologyMap_comp,← Functor.map_comp,
    originalCartierDualTranslatedConeQuotient_inr,Functor.map_comp,homologyMap_comp,
    ModuleCat.comp_apply]
  exact originalCartierDualTranslatedQuotientPointH0_restriction C E σ _

/-- The residue representative's older total(sheaf cone) quotient agrees
on the SAME second summand with the direct cone(total) receiver. The
single-row normalization is kept explicitly in this equality. -/
theorem originalCartierDualTruncatedConeQuotientPointH0_shared_inr
    (y : ((BC).obj Z).homology c) :
    originalCartierDualTranslatedQuotientPointH0 C E σ
      (homologyMap ((BC).map
        (serreCechTotalMap R C.dimension
          (mappingCone.inr (originalCartierDualSheafTruncationArrow C E.ι hI hO)) ≫
        originalCartierDualSheafConeQuotientTotal C E.ι hI hO ≫
        (serreCechSingleIso R C.dimension
          (originalCartierDualAmbientRow C E.ι hI hO).X₃ c).hom)) c y) =
    originalCartierDualTruncatedConeQuotientPointH0 C E σ
      (homologyMap ((BC).map (mappingCone.inr a)) c y) := by
  rw [originalCartierDualTranslatedConeQuotient_shared_inr,
    Functor.map_comp,homologyMap_comp]
  rfl
end ArithCoh.Faltings.RiemannRochConstruction
