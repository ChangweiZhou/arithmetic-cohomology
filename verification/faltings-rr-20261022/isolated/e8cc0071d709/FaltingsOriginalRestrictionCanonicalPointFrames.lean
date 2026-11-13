import RequestProject.Faltings.OriginalSupportedNormLineCoordinates
import FaltingsRROriginalQuotientH0Construction07Check

/-! SOURCE ONLY / UNCOMPILED. Literal existing-map composition for the actual
restriction numerator and its unit denominator. This preserves the original
canonical K-bases, their scalar extensions, and the original supported complex
quotient H0. It does not choose a new basis, product norm, or intersection.
The arithmetic RR instance uses E = actualRRHorizontalCartier and
N = actualRRDivisorSheaf, including D = p for self restriction. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Archimedean
open scoped TensorProduct Classical
local macro "restrictionPointUnit%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
    `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitLine)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)

/-- The canonical restriction H0 is carried to the literal original complex
supported quotient using only the already fixed closed-immersion and base
change maps. Its domain is the SAME domain as the canonical numerator basis. -/
def originalSupportedCanonicalPointScalarExtension :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[K] (K ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C σ))
        (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
    (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)).trans
      ((LinearEquiv.baseChange (𝓞 K) ℂ _ _
        (originalSupportedQuotientEquiv C E N).symm).trans
          (arithmeticOriginalQuotientH0 C σ E N hN))

/-- The SAME unit denominator uses its original pullback-unit H0 map before
the original quotient base change. It is not replaced by a trivial line. -/
def originalSupportedUnitPointScalarExtension :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[K] (K ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0)) ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C σ))
        (restrictQuot (arithmeticComplexSupportInclusion C σ E)
          (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
    (HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0)).trans
      ((LinearEquiv.baseChange (𝓞 K) ℂ _ _
        (originalSupportedUnitQuotientEquiv C E).symm).trans
          (arithmeticOriginalQuotientH0 C σ E (SheafOfModules.unit C.X.ringCatSheaf)
            ((restrictionPointUnit%) C)))

/-- The numerator frame is precisely baseChange/map of the fixed canonical
arithmetic restriction basis. No finBasis on the complex target is chosen. -/
def originalSupportedCanonicalPointBasis :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Basis (Fin (originalSupportedCanonicalDetData C E N hN).rank) ℂ
      (HR (baseHom (complexFibreMap C σ))
        (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ((originalSupportedCanonicalDetData C E N hN).basis.baseChange ℂ).map
    (originalSupportedCanonicalPointScalarExtension C E N hN σ)

/-- The denominator frame is the same scalar extension of the fixed actual
H0(E,O_E) basis, transported through its own original comparison. -/
def originalSupportedUnitPointBasis :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Basis (Fin (originalSupportedUnitDetData C E).rank) ℂ
      (HR (baseHom (complexFibreMap C σ))
        (restrictQuot (arithmeticComplexSupportInclusion C σ E)
          (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) 0) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ((originalSupportedUnitDetData C E).basis.baseChange ℂ).map
    (originalSupportedUnitPointScalarExtension C E σ)

#print axioms originalSupportedCanonicalPointScalarExtension
#print axioms originalSupportedUnitPointScalarExtension
#print axioms originalSupportedCanonicalPointBasis
#print axioms originalSupportedUnitPointBasis
end ArithCoh.Faltings.RiemannRochConstruction
