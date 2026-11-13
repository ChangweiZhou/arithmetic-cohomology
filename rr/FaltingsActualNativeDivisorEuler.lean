import FaltingsActualNativeSignedEuler
import FaltingsOriginalNativeUnitRankSeed
import Mathlib.Tactic.Ring

/-! SOURCE ONLY / UNCOMPILED. Same actual O(D), independently fixed generic
prime degree, and actual generic unit H1. No assumed RR or cohomology rank. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean
open scoped Classical BigOperators
local macro "nativeActualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nativeActualEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

theorem actualOriginalDivisorEulerRank_finiteDegree
    (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C))
    (D : (nativeActualLines% actualRRDivisor) C) :
    ((originalHRRank C ((nativeActualLines% actualRRDivisorSheaf) C hregular hdim D) 0 : ℝ) -
      originalHRRank C ((nativeActualLines% actualRRDivisorSheaf) C hregular hdim D) 1) =
      (∑ p ∈ D.1.support, (D.1 p : ℝ) *
        (nativeActualEuler% actualRRPrimeGenericDegree) C hregular hdim p) +
      1 - (Module.finrank K (HR (baseHom (genericFibreMap C))
        (SheafOfModules.unit (genericFibre C).ringCatSheaf) 1) : ℝ) := by
  have hs := (nativeActualEuler% actualRRNativeEuler_divisor_finiteSum)
    C hregular hdim D
  change ((originalHRRank C ((nativeActualLines% actualRRDivisorSheaf) C hregular hdim D) 0 : ℝ) -
    originalHRRank C ((nativeActualLines% actualRRDivisorSheaf) C hregular hdim D) 1) =
      ((originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 0 : ℝ) -
        originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 1) + _ at hs
  rw [originalNativeUnitEulerRank C σ hSmooth hGI] at hs
  rw [hs]
  ring

#print axioms actualOriginalDivisorEulerRank_finiteDegree
end ArithCoh.Faltings.RiemannRochConstruction
