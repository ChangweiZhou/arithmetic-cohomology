import FaltingsRRActualSignedDivisorLines
import FaltingsRRActualComplexFold
import FaltingsRRActualVerticalSignedFactors

/- Literal vertical head removal in the SAME actual signed divisor fold. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "actualFold%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualComplexFold
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

private def actualRRComplexFiniteSheafList_vertical_consIso
    (σ : K →+* ℂ) (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (ps : List ((actualLines% actualRRPrime) C)) :
    (actualFold% actualRRComplexFiniteSheafList) C hregular hdim σ d (p :: ps) ≅
      (actualFold% actualRRComplexFiniteSheafList) C hregular hdim σ d ps :=
  sheafTensorIso
    ((verticalFactors% actualRRVerticalIntegerPrimeComplexUnitIso)
      C hregular hdim p hp σ (d p)) (Iso.refl _) ≪≫ sheafTensorLeftUnitIso _

/-- Both endpoints are pullbacks of the original fixed arithmetic folds.
No independently chosen isomorphic line replaces either endpoint. -/
private def actualRRFiniteSheafList_vertical_consPullbackIso
    (σ : K →+* ℂ) (d : (actualLines% actualRRPrime) C →₀ ℤ)
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (ps : List ((actualLines% actualRRPrime) C)) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      ((actualLines% actualRRFiniteSheafList) C hregular hdim d (p :: ps)) ≅
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps) :=
  (actualFold% actualRRFiniteSheafList_complexPullbackIso) C hregular hdim σ d (p :: ps) ≪≫
    actualRRComplexFiniteSheafList_vertical_consIso C hregular hdim σ d p hp ps ≪≫
    ((actualFold% actualRRFiniteSheafList_complexPullbackIso) C hregular hdim σ d ps).symm

#print axioms actualRRComplexFiniteSheafList_vertical_consIso
#print axioms actualRRFiniteSheafList_vertical_consPullbackIso
end ArithCoh.Faltings.RiemannRochConstruction
