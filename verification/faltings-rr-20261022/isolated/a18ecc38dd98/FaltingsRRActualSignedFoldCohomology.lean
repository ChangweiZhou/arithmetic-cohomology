import FaltingsRRActualSignedFoldRowAttachment
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology

/-! Actual original signed-fold inclusion squares on cohomology.
Only the two already checked sheaf-map equalities and existing map_comp are
used. No κ bijectivity, δ equation, or metric compatibility is an assumption. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration
open scoped Classical TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualFold%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedFoldRowAttachment
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "actualCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
  (σ : K →+* ℂ) (M : C.X.Modules) (hM : LocallyRankOne M)

local notation "Iₚ" => (actualLines% actualRRPrimeNegative) C p
local notation "Pₚ" => (actualLines% actualRRPrimePositive) C hregular hdim p
local notation "hIₚ" => (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "fσ" => complexFibreι C σ
local notation "PBσ" => Scheme.Modules.pullback (fσ)
local notation "φσ" => baseHom (complexFibreMap C σ)
attribute [local instance] actualPrimeSupportIntegral
local instance actualComplexHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

/-- The actual negative fold inclusion square, in every degree, retaining
exact original tensor pullback and ideal multiplication maps. -/
private theorem actualRRNegativeOrderedH_inclusion (r : ℕ) :
    (cohomologyLinearMap (φσ)
      (iteratedInclusion (complexFibreMap C σ) (complexLine C σ M)
        (primeHorizontalOrderedPoints C (Eₚ) σ)) r).comp
      (cohomologyLinearMap (φσ)
        ((actualFold% actualRRNegativeOrderedMap) C hregular hdim p hp σ M hM) r) =
    let c := commonFrames (Iₚ) M (hIₚ) hM
    cohomologyLinearMap (φσ)
      ((originalTensorPullbackIso (fσ) c.U c.A c.B c.iSup_eq_top).inv ≫
        (PBσ).map ((twistDownIdealTensorIso (Eₚ).ι M hM).hom ≫
          (insertionSequence (Eₚ).ι M).f)) r := by
  rw [← ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology.map_comp]
  exact congrArg (fun k => cohomologyLinearMap (φσ) k r)
    ((actualFold% actualRRNegativeOrderedMap_inclusion) C hregular hdim p hp σ M hM)

/-- The actual positive fold inclusion square retains the SAME checked
cancellation map, not any independently chosen inverse line identification. -/
private theorem actualRRPositiveOrderedH_inclusion (r : ℕ) :
    (cohomologyLinearMap (φσ)
      (iteratedInclusion (complexFibreMap C σ)
        (complexLine C σ (sheafTensor (Pₚ) M))
        (primeHorizontalOrderedPoints C (Eₚ) σ)) r).comp
      (cohomologyLinearMap (φσ)
        ((actualFold% actualRRPositiveOrderedMap) C hregular hdim p hp σ M hM) r) =
    cohomologyLinearMap (φσ)
      ((PBσ).map
        (((actualCancel% actualRRPositiveCancellation) C hregular hdim p M hM).inv ≫
          (insertionSequence (Eₚ).ι (sheafTensor (Pₚ) M)).f)) r := by
  rw [← ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology.map_comp]
  exact congrArg (fun k => cohomologyLinearMap (φσ) k r)
    ((actualFold% actualRRPositiveOrderedMap_inclusion) C hregular hdim p hp σ M hM)

#print axioms actualRRNegativeOrderedH_inclusion
#print axioms actualRRPositiveOrderedH_inclusion
end ArithCoh.Faltings.RiemannRochConstruction
