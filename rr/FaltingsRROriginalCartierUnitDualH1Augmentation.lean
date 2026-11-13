import FaltingsRROriginalCartierTranslatedH1

/-! SOURCE ONLY / UNCOMPILED. The SAME unit dual left-roof coefficient
map followed by the existing full-H1 receiver equals the SAME original
right roof followed by translated Cech H1 and arithmeticPointH1. The sole
homotopy is arithmeticSerreGeometricModelLift_homotopy. No new roof,
comparison, trace functional or cohomology-square assumption is introduced. -/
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
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "SO" => arithmeticSerreTarget C O hO
local notation "hSO" => arithmeticSerreTarget_locallyRankOne C O hO
local notation "NO" => arithmeticSerreTargetFiniteModel C O hO
local notation "c" => (C.codimension : ℤ)
local instance : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C O hO
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "l" => arithmeticSerreGeometricRoofLeft C O hO
local notation "r" => arithmeticSerreGeometricRoofRight C O hO
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- The actual unit geometric left roof and existing coefficient map. -/
def originalCartierUnitDualRoofCoefficient :=
  (BC).map l ≫ originalCartierUnitDualCoefficientMap C E σ

/-- The original translated SO H1, followed by the original arithmetic
point H1. Full H1 is retained at both stages. -/
def originalCartierUnitTranslatedPointH1 :
    ((BC).obj (originalCartierTranslatedCech C SO)).homology (c+1) ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ SO) 1 :=
  (originalCartierTranslatedArithmeticH1 C σ SO hSO).trans
    (arithmeticPointH1 C₀ σ SO hSO)

/-- Every original unit roof H1 class, not only the image of a selected
cycle, is read through the original right augmentation. The degree is c+1
with its original unsigned translation; there is no hidden sign. -/
theorem originalCartierUnitDualTotalPointH1_augmentation :
    (originalCartierUnitDualTotalPointH1 C E σ).toLinearMap.comp
      (homologyMap (originalCartierUnitDualRoofCoefficient C E σ) (c+1)).hom =
    (originalCartierUnitTranslatedPointH1 C σ).toLinearMap.comp
      (homologyMap ((BC).map r) (c+1)).hom := by
  let v := arithmeticSerreGeometricModelLift C O hO NO
  haveI : QuasiIso v := arithmeticSerreGeometricModelLift_quasiIso C O hO NO
  haveI : QuasiIsoAt (originalCartierUnitDualFiniteComplexMap C E σ) (c+1) := by
    convert originalCartierUnitDualFiniteComplexMap_H1 C E σ using 1 <;>
      have h := C.codimension_add_one <;> omega
  have hl : (BC).map v ≫ originalCartierUnitDualRoofCoefficient C E σ =
      originalCartierUnitDualFiniteComplexMap C E σ := by
    simp only [originalCartierUnitDualRoofCoefficient,
      originalCartierUnitDualFiniteComplexMap, v, Functor.map_comp, Category.assoc]
  have H₀ : Homotopy (v ≫ r) (arithmeticSerreModelToTranslatedCech C O hO NO) :=
    arithmeticSerreGeometricModelLift_homotopy C O hO NO
  have H := (F).mapHomotopy H₀
  ext x
  obtain ⟨z,rfl⟩ :=
    (ModuleCat.epi_iff_surjective (homologyMap ((BC).map v) (c+1))).1 inferInstance x
  simp only [LinearMap.comp_apply]
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, hl]
  change originalCartierFinitePointH1 C₀ SO hSO NO σ c
    (inv (homologyMap (originalCartierUnitDualFiniteComplexMap C E σ) (c+1))
      (homologyMap (originalCartierUnitDualFiniteComplexMap C E σ) (c+1) z)) = _
  rw [← ModuleCat.comp_apply, IsIso.hom_inv_id, ModuleCat.id_apply]
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, ← Functor.map_comp,
    H.homologyMap_eq (c+1)]
  exact (originalCartierTranslatedArithmeticH1_model C σ SO hSO NO z).symm

end ArithCoh.Faltings.RiemannRochConstruction
