import FaltingsRROriginalCartierTranslatedH0
import RequestProject.SerreLambda.CommonTwistSerreRoof

/-! PRIVATE SOURCE / UNCOMPILED. The inverse of the SAME common dual
finite lift is compared with its ORIGINAL geometric right roof. The proof
uses the already established model-lift homotopy, not a newly chosen
cohomology identification or a trace normalization. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.DRR.Divisor ArithCoh.Projective ArithCoh.SheafCoh
open scoped TensorProduct nonZeroDivisors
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
local notation "u" => immersionIdealInclusion E.ι
local notation "SI" => arithmeticSerreTarget C I hI
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I hI
local notation "NI" => arithmeticSerreTargetFiniteModel C I hI
local notation "c" => (C.codimension : ℤ)
local instance : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C I hI
local instance : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C O hO
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Z" => serreCechTotal R C.dimension
  (arithmeticCommonTwistSerreTruncation C I O hI hO u)
local notation "l" => arithmeticCommonTwistSerreRoofLeft C I O hI hO u
local notation "r" => arithmeticCommonTwistSerreRoofRight C I O hI hO u
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- SAME common truncation to the literal complex-coefficient dual total. -/
def originalCartierCommonDualRoofCoefficient :=
  (BC).map l ≫ originalCartierCommonDualCoefficientMap C E σ

/-- SAME original translated SI Cech H0, then original arithmetic point H0. -/
def originalCartierCommonTranslatedPointH0 :
    ((BC).obj (originalCartierTranslatedCech C SI)).homology c ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ SI) 0 :=
  (originalCartierTranslatedArithmeticH0 C σ SI).trans
    (arithmeticPointH0 C₀ σ SI hSI)

private def cartierCommonOriginalGeometricLift :=
  arithmeticSerreGeometricModelLift C I hI NI ≫
    serreCechTotalMap R C.dimension
      (arithmeticCommonTwistSerreTruncationLeft C I O hI hO u)

/-- No finite-image restriction: quasi-isomorphism of the actual finite
lift extends the original homotopy comparison to every common H0 class. -/
theorem originalCartierCommonDualTotalPointH0_augmentation :
    (originalCartierCommonDualTotalPointH0 C E σ).toLinearMap.comp
      (homologyMap (originalCartierCommonDualRoofCoefficient C E σ) c).hom =
    (originalCartierCommonTranslatedPointH0 C E σ).toLinearMap.comp
      (homologyMap ((BC).map r) c).hom := by
  let v := cartierCommonOriginalGeometricLift C E
  haveI : QuasiIso v := by
    letI := arithmeticSerreGeometricModelLift_quasiIso C I hI NI
    letI := arithmeticCommonTwistSerreTruncationLeft_cech_quasiIso C I O hI hO u
    exact inferInstanceAs (QuasiIso (_ ≫ _))
  haveI := originalCartierCommonDualFiniteComplexMap_H0 C E σ
  have hl : (BC).map v ≫ originalCartierCommonDualRoofCoefficient C E σ =
      originalCartierCommonDualFiniteComplexMap C E σ := by
    unfold originalCartierCommonDualRoofCoefficient originalCartierCommonDualFiniteComplexMap
    rw [← Functor.map_comp_assoc]
    congr 2
    dsimp [v,cartierCommonOriginalGeometricLift,originalCartierFiniteDualLift]
    rw [Category.assoc,arithmeticCommonTwistSerreRoofLeft_left]
    rfl
  have H₀ : Homotopy (v ≫ r) (arithmeticSerreModelToTranslatedCech C I hI NI) := by
    simpa only [v,cartierCommonOriginalGeometricLift,Category.assoc,
      arithmeticCommonTwistSerreRoofRight_left,arithmeticSerreGeometricRoofRight] using
      arithmeticSerreGeometricModelLift_homotopy C I hI NI
  have H := (F).mapHomotopy H₀
  ext x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap ((BC).map v) c)).1 inferInstance x
  simp only [LinearMap.comp_apply]
  rw [← ModuleCat.comp_apply,← homologyMap_comp,hl]
  change originalCartierFinitePointH0 C₀ SI hSI NI σ c
    (inv (homologyMap (originalCartierCommonDualFiniteComplexMap C E σ) c)
      (homologyMap (originalCartierCommonDualFiniteComplexMap C E σ) c z)) = _
  rw [← ModuleCat.comp_apply,IsIso.hom_inv_id,ModuleCat.id_apply]
  rw [← ModuleCat.comp_apply,← homologyMap_comp,← Functor.map_comp,H.homologyMap_eq c]
  exact (originalCartierTranslatedArithmeticH0_model C σ SI hSI NI z).symm

end ArithCoh.Faltings.RiemannRochConstruction
