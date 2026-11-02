import FaltingsRRActualNativeDivisorDegree
import RequestProject.Faltings.Calculus.OriginalVerticalComponentAnyLineLogEuler

/- Literal logNorm(v) application to the SAME original O(D) restriction.
The geometric degree is independent of Euler; both H0 and H1 remain. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.Faltings.Calculus
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualRestriction%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "v" => (actualDegree% actualRRVerticalPlace) C p hp
local notation "hx" => (actualDegree% actualRRVerticalPlace_image) C p hp
local notation "V" => (actualDegree% actualRRNativeVerticalScheme) C p hp
local notation "π" => originalVerticalComponentToResidueField C p v hx

private def actualRRNativeLineLogEuler (L : (V).Modules) : ℝ :=
  Real.log (Nat.card (HR (baseHom π) L 0)) -
    Real.log (Nat.card (HR (baseHom π) L 1))

private theorem actualRRNativeLineLogEuler_eq (L : (V).Modules) (hL : LocallyRankOne L) :
    actualRRNativeLineLogEuler C p hp L =
      (originalVerticalComponent_anyLine_eulerDimension C p v hx L hL : ℝ) *
        Real.log (Ideal.absNorm (v).asIdeal) := by
  simpa only [actualRRNativeLineLogEuler,
    originalVerticalComponent_anyLine_eulerDimension, Int.cast_sub, Int.cast_natCast]
    using originalVerticalComponent_anyLine_logEuler_absNorm C p v hx L hL

variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (D : (actualLines% actualRRDivisor) C)

private def actualRRNativeDivisorArithmeticDegree : ℝ :=
  ((actualRestriction% actualRRNativeDivisorRestrictionDegree)
      C hregular hdim D p hp : ℝ) * Real.log (Ideal.absNorm (v).asIdeal)

private theorem actualRRNativeDivisorArithmeticDegree_logEuler :
    actualRRNativeLineLogEuler C p hp
        ((actualRestriction% actualRRNativeDivisorRestriction) C hregular hdim D p hp) -
      actualRRNativeLineLogEuler C p hp (SheafOfModules.unit (V).ringCatSheaf) =
      actualRRNativeDivisorArithmeticDegree C p hp hregular hdim D := by
  let L := (actualRestriction% actualRRNativeDivisorRestriction) C hregular hdim D p hp
  let hL := (actualRestriction% actualRRNativeDivisorRestriction_locallyRankOne)
    C hregular hdim D p hp
  let O := SheafOfModules.unit (V).ringCatSheaf
  let hO := originalUnit_locallyRankOne V
  let eL := originalVerticalComponent_anyLine_eulerDimension C p v hx L hL
  let eO := originalVerticalComponent_anyLine_eulerDimension C p v hx O hO
  change actualRRNativeLineLogEuler C p hp L - actualRRNativeLineLogEuler C p hp O = _
  calc
    actualRRNativeLineLogEuler C p hp L - actualRRNativeLineLogEuler C p hp O =
        (eL : ℝ) * Real.log (Ideal.absNorm (v).asIdeal) -
          (eO : ℝ) * Real.log (Ideal.absNorm (v).asIdeal) := by
      rw [actualRRNativeLineLogEuler_eq C p hp L hL,
        actualRRNativeLineLogEuler_eq C p hp O hO]
    _ = ((eL - eO : ℤ) : ℝ) * Real.log (Ideal.absNorm (v).asIdeal) := by
      rw [Int.cast_sub, sub_mul]
    _ = actualRRNativeDivisorArithmeticDegree C p hp hregular hdim D :=
      congrArg (fun n : ℤ => (n : ℝ) * Real.log (Ideal.absNorm (v).asIdeal))
        ((actualRestriction% actualRRNativeDivisorRestrictionDegree_euler)
          C hregular hdim D p hp)

#print axioms actualRRNativeLineLogEuler_eq
#print axioms actualRRNativeDivisorArithmeticDegree_logEuler
end ArithCoh.Faltings.RiemannRochConstruction
