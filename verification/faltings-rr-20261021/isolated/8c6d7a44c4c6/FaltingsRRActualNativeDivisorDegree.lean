import FaltingsRRActualSignedDivisorLines
import FaltingsRRActualVerticalGeometricDegree
import RequestProject.RelativeCanonical.PullbackLocalFramesCore

/- Literal application to the fixed signed O(D), retaining the original
native vertical immersion and the independent geometric degree. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (D : (actualLines% actualRRDivisor) C)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)

private def actualRRNativeDivisorRestriction :
    ((actualDegree% actualRRNativeVerticalScheme) C p hp).Modules :=
  (Scheme.Modules.pullback
    (originalVerticalComponentImmersion C p ((actualDegree% actualRRVerticalPlace) C p hp)
      ((actualDegree% actualRRVerticalPlace_image) C p hp))).obj
    ((actualLines% actualRRDivisorSheaf) C hregular hdim D)

private theorem actualRRNativeDivisorRestriction_locallyRankOne :
    LocallyRankOne (actualRRNativeDivisorRestriction C hregular hdim D p hp) :=
  pullback_locallyRankOne _ _
    ((actualLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)

private def actualRRNativeDivisorRestrictionDegree : ℤ :=
  (actualDegree% actualRRNativeLineDegree) C p hp
    (actualRRNativeDivisorRestriction C hregular hdim D p hp)
    (actualRRNativeDivisorRestriction_locallyRankOne C hregular hdim D p hp)

private theorem actualRRNativeDivisorRestrictionDegree_euler :
    originalVerticalComponent_anyLine_eulerDimension C p
      ((actualDegree% actualRRVerticalPlace) C p hp)
      ((actualDegree% actualRRVerticalPlace_image) C p hp)
      (actualRRNativeDivisorRestriction C hregular hdim D p hp)
      (actualRRNativeDivisorRestriction_locallyRankOne C hregular hdim D p hp) -
    originalVerticalComponent_anyLine_eulerDimension C p
      ((actualDegree% actualRRVerticalPlace) C p hp)
      ((actualDegree% actualRRVerticalPlace_image) C p hp)
      (SheafOfModules.unit ((actualDegree% actualRRNativeVerticalScheme) C p hp).ringCatSheaf)
      (originalUnit_locallyRankOne _) =
      actualRRNativeDivisorRestrictionDegree C hregular hdim D p hp :=
  (actualDegree% actualRRNativeLineDegree_euler) C p hp
    (actualRRNativeDivisorRestriction C hregular hdim D p hp)
    (actualRRNativeDivisorRestriction_locallyRankOne C hregular hdim D p hp)

#print axioms actualRRNativeDivisorRestriction_locallyRankOne
#print axioms actualRRNativeDivisorRestrictionDegree_euler
end ArithCoh.Faltings.RiemannRochConstruction
