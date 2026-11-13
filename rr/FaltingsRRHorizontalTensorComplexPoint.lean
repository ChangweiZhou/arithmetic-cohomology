import FaltingsRRHorizontalTensorComplexDeterminant
import FaltingsRRHorizontalUnitRestrictionDegree
import FaltingsRRHorizontalTensorPointScalar

/-! SOURCE ONLY / UNCOMPILED. Literal point-evaluation readback for the two
retained canonical complex maps. No new map, basis, unit, or determinant. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Archimedean
open scoped TensorProduct Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
  (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "LM" => sheafTensor L M
local notation "hLM" => sheafTensor_locallyRankOne L M hL hM
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "R[" N "]" => (Scheme.Modules.pullback E.ι).obj N
local notation "φ" => baseHom (E.ι ≫ C.f)
local notation "Qσ[" N "]" => HR (baseHom (complexFibreMap C σ))
  (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0

/-- The exact product ComplexEquiv evaluates by the exact product E-map. -/
theorem actualRRNormTensorProductComplex_point (j : J) (x : Qσ[LM]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointEvaluation C E σ L j
      (actualRRNormTensorProductComplexEquiv C E L M hL hM σ x) =
    actualRRRestrictionPointMap C E σ LM L
      (actualRRNormTensorProductSheafMap C E L M hL hM) j
      (actualRRRestrictionPointEvaluation C E σ LM j x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let y := (originalSupportedCanonicalPointScalarExtension C E LM hLM σ).symm x
  have hn := actualRRRestrictionCanonicalPoint_natural C E σ LM L hLM hL
    (actualRRNormTensorProductSheafMap C E L M hL hM) j y
  rw [actualRRNormTensorProductSheafMap_H0] at hn
  have hg : (LinearEquiv.baseChange K ℂ _ _
      (actualRRNormTensorProductGenericEquiv C E L M hL hM)) y =
      (((actualRRNormTensorProductMap C E L M hL hM).baseChange K).baseChange ℂ) y := rfl
  simpa only [actualRRNormTensorProductComplexEquiv, LinearEquiv.trans_apply,
    hg, y, LinearEquiv.apply_symm_apply] using hn

private theorem cohLin_comp_FTCP.{w} {X : Scheme.{w}} {R : Type w} [CommRing R]
    (ψ : R →+* Γ(X, ⊤)) {A B D : X.Modules} (g : A ⟶ B) (h : B ⟶ D) :
    ArithCoh.TwistGeneration.cohomologyLinearMap ψ (g ≫ h) 0 =
      ArithCoh.TwistGeneration.cohomologyLinearMap ψ h 0 ∘ₗ
        ArithCoh.TwistGeneration.cohomologyLinearMap ψ g 0 := by
  ext a
  rw [LinearMap.comp_apply, ArithCoh.TwistGeneration.cohomologyLinearMap_apply,
    ArithCoh.TwistGeneration.cohomologyLinearMap_apply,
    ArithCoh.TwistGeneration.cohomologyLinearMap_apply, Functor.map_comp, H'map_comp]

/-- The exact right ComplexEquiv evaluates by the actual O_E functional,
followed by the inverse PB-unit comparison ALREADY in the unit extension. -/
theorem actualRRNormTensorRightComplex_point (j : J) (x : Qσ[M]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointEvaluation C E σ O j
      (actualRRNormTensorRightComplexEquiv C E L M hL hM σ x) =
    actualRRRestrictionPointMap C E σ M O
      (actualRRNormTensorRightSheafMap C E L M hL hM ≫ (pullbackUnitIso E.ι).inv) j
      (actualRRRestrictionPointEvaluation C E σ M j x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let y := (originalSupportedCanonicalPointScalarExtension C E M hM σ).symm x
  let f := actualRRNormTensorRightMap C E L M hL hM
  let u := originalSupportedPullbackUnitH0Equiv C E
  letI : Module.Finite (𝓞 K) (HR φ ((Scheme.Modules.pullback E.ι).obj O) 0) :=
    curve_restrict_H0_finite C E O (locallyRankOne_unit C.X)
  let uC := LinearEquiv.baseChange K ℂ _ _ (ArithCoh.DRR.baseChangeEquiv (K := K) u)
  let z := ((f.baseChange K).baseChange ℂ) y
  have ha : ArithCoh.TwistGeneration.cohomologyLinearMap φ
      (actualRRNormTensorRightSheafMap C E L M hL hM ≫ (pullbackUnitIso E.ι).inv) 0 =
      u.symm.toLinearMap ∘ₗ f := by
    have hinv : u.symm.toLinearMap = ArithCoh.TwistGeneration.cohomologyLinearMap φ
        (pullbackUnitIso E.ι).inv 0 := rfl
    rw [cohLin_comp_FTCP, actualRRNormTensorRightSheafMap_H0, hinv]
  have hu := actualRRUnitRestriction_scalarExtension C E σ (uC.symm z)
  change originalSupportedUnitPointScalarExtension C E σ (uC (uC.symm z)) =
    originalSupportedCanonicalPointScalarExtension C E O (locallyRankOne_unit C.X) σ
      (uC.symm z) at hu
  rw [LinearEquiv.apply_symm_apply] at hu
  have hn := actualRRRestrictionCanonicalPoint_natural C E σ M O hM
    (locallyRankOne_unit C.X)
    (actualRRNormTensorRightSheafMap C E L M hL hM ≫ (pullbackUnitIso E.ι).inv) j y
  rw [ha] at hn
  have hz : (((u.symm.toLinearMap ∘ₗ f).baseChange K).baseChange ℂ) y = uC.symm z := by
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply, uC, z, ArithCoh.DRR.baseChangeEquiv]
    rfl
  rw [hz, ← hu] at hn
  have hg : (LinearEquiv.baseChange K ℂ _ _
      (actualRRNormTensorRightGenericEquiv C E L M hL hM)) y = z := rfl
  simpa only [actualRRNormTensorRightComplexEquiv, LinearEquiv.trans_apply,
    hg, y, LinearEquiv.apply_symm_apply] using hn
end ArithCoh.Faltings.RiemannRochConstruction
