import FaltingsRRActualSignedDivisorLines
import FaltingsRRActualVerticalComplexUnit
import RequestProject.Archimedean.OriginalTensorPullbackNormalization
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/- Literal applications to the fixed signed prime factors. No new metric datum. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open ArithCoh.Archimedean ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.DRR.Divisor
open scoped Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The positive inverse uses the SAME original ideal evaluation, not an
independently chosen trivialization of an isomorphic complex line. -/
private def actualRRVerticalPositiveComplexUnitIso
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (σ : K →+* ℂ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      ((actualLines% actualRRPrimePositive) C hregular hdim p) ≅
      SheafOfModules.unit (complexFibre C σ).ringCatSheaf := by
  let f := complexFibreι C σ
  let A := (actualLines% actualRRPrimeNegative) C p
  let B := (actualLines% actualRRPrimePositive) C hregular hdim p
  let c := commonFrames A B
    ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
    ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
  exact (sheafTensorLeftUnitIso ((Scheme.Modules.pullback f).obj B)).symm ≪≫
    sheafTensorIso ((verticalUnit% actualRRVerticalComplexUnitIso) C p hp σ).symm
      (Iso.refl _) ≪≫
    (originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top).symm ≪≫
    (Scheme.Modules.pullback f).mapIso
      ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p) ≪≫
    pullbackUnitIso f

/-- Every signed power is the fixed original recursion, using only the
normalized tensor pullback and the preceding original inverse evaluation. -/
private def actualRRVerticalPrimePowerComplexUnitIso
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (σ : K →+* ℂ) (positive : Bool) : (n : ℕ) →
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      ((actualLines% actualRRPrimePower) C hregular hdim p positive n) ≅
      SheafOfModules.unit (complexFibre C σ).ringCatSheaf
  | 0 => pullbackUnitIso (complexFibreι C σ)
  | n + 1 => by
      let A := if positive then (actualLines% actualRRPrimePositive) C hregular hdim p
        else (actualLines% actualRRPrimeNegative) C p
      let B := (actualLines% actualRRPrimePower) C hregular hdim p positive n
      have hA : LocallyRankOne A := by
        cases positive
        · exact (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
        · exact (actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
      let c := commonFrames A B hA
        ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n)
      have eA : (Scheme.Modules.pullback (complexFibreι C σ)).obj A ≅
          SheafOfModules.unit (complexFibre C σ).ringCatSheaf := by
        cases positive
        · exact (verticalUnit% actualRRVerticalComplexUnitIso) C p hp σ
        · exact actualRRVerticalPositiveComplexUnitIso C hregular hdim p hp σ
      exact originalTensorPullbackIso (complexFibreι C σ) c.U c.A c.B c.iSup_eq_top ≪≫
        sheafTensorIso eA
          (actualRRVerticalPrimePowerComplexUnitIso p hp σ positive n) ≪≫
        sheafTensorLeftUnitIso _

/-- The literal integer factor used by actualRRDivisorSheaf. -/
private def actualRRVerticalIntegerPrimeComplexUnitIso
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (σ : K →+* ℂ) (z : ℤ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z) ≅
      SheafOfModules.unit (complexFibre C σ).ringCatSheaf := by
  cases z with
  | ofNat n => exact actualRRVerticalPrimePowerComplexUnitIso C hregular hdim p hp σ true n
  | negSucc n =>
      exact actualRRVerticalPrimePowerComplexUnitIso C hregular hdim p hp σ false (n + 1)

/-- Original point-pullback coordinates forced by that SAME signed factor map. -/
private def actualRRVerticalIntegerPrimePointCoordinates
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (σ : K →+* ℂ) (z : ℤ) (q : Spec (CommRingCat.of ℂ) ⟶ complexFibre C σ) :
    GeometricComplexPointFibre
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj
        ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)) q ≃ₗ[ℂ] ℂ :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback q).mapIso
        (actualRRVerticalIntegerPrimeComplexUnitIso C hregular hdim p hp σ z) ≪≫
          pullbackUnitIso q) ≪≫ geometricComplexUnitFibreIso).toLinearEquiv

/-- Existing genuine Hermitian construction in the original inclusion/evaluation
coordinate. Its coefficient is the canonical unit coefficient, not supplied. -/
private def actualRRVerticalIntegerPrimePointCore
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (σ : K →+* ℂ) (z : ℤ) (q : Spec (CommRingCat.of ℂ) ⟶ complexFibre C σ) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre
        ((Scheme.Modules.pullback (complexFibreι C σ)).obj
          ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)) q) :=
  geometricFibreWeightedHermitianCore _ q
    (actualRRVerticalIntegerPrimePointCoordinates C hregular hdim p hp σ z q) 1 zero_lt_one

private theorem actualRRVerticalIntegerPrimePointCore_norm
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (σ : K →+* ℂ) (z : ℤ) (q : Spec (CommRingCat.of ℂ) ⟶ complexFibre C σ)
    (a : GeometricComplexPointFibre
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj
        ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)) q) :
    letI := actualRRVerticalIntegerPrimePointCore C hregular hdim p hp σ z q
    letI : NormedAddCommGroup
      (GeometricComplexPointFibre
        ((Scheme.Modules.pullback (complexFibreι C σ)).obj
          ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)) q) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖a‖ = ‖actualRRVerticalIntegerPrimePointCoordinates C hregular hdim p hp σ z q a‖ := by
  simpa only [div_one] using geometricFibreWeightedHermitianCore_norm
    ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)) q
    (actualRRVerticalIntegerPrimePointCoordinates C hregular hdim p hp σ z q) 1 zero_lt_one a

#print axioms actualRRVerticalPositiveComplexUnitIso
#print axioms actualRRVerticalIntegerPrimeComplexUnitIso
#print axioms actualRRVerticalIntegerPrimePointCoordinates
#print axioms actualRRVerticalIntegerPrimePointCore_norm
end ArithCoh.Faltings.RiemannRochConstruction
