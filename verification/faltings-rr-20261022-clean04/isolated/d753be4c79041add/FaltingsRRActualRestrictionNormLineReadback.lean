import FaltingsRRActualSignedDivisorLines
import RequestProject.Faltings.OriginalSupportedNormLineHaarFinite

/-! literal finite restriction readback. This file only applies
the existing numerator/unit-denominator producer to the already constructed
same arithmetic divisor and horizontal closure. It does not construct a
metric, change a pairing, or assert the final restriction/intersection rule.
The self case is the same theorem with D = finitePrime ... p.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open scoped Classical BigOperators nonZeroDivisors
local macro "restrictionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "restrictionMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "restrictionUnit%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
    `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitLine)

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (D : (restrictionLines% actualRRDivisor) C)
  (p : (restrictionLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)

/-- The actual restriction norm lattice retains the actual unit denominator. -/
theorem actualRRRestrictionNormLineCanonicalLattice_readback :
    let E := (restrictionLines% actualRRHorizontalCartier) C hregular hdim p hp
    let N := (restrictionLines% actualRRDivisorSheaf) C hregular hdim D
    let hN := (restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D
    originalSupportedNormLineCanonicalLattice C E N hN =
      (originalSupportedCanonicalDetData C E N hN).lattice *
        (originalSupportedUnitDetData C E).lattice⁻¹ := rfl

/-- The already proved Haar conversion, on those SAME actual carriers.
The basis-change scalar is retained, not set to one. -/
theorem actualRRRestrictionNormLineHaarFinite_readback :
    let E := (restrictionLines% actualRRHorizontalCartier) C hregular hdim p hp
    let N := (restrictionLines% actualRRDivisorSheaf) C hregular hdim D
    let hN := (restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D
    (ZLattice.covolume ((restrictionMiddle% originalMiddleVolumeLattice) C E N hN) volume /
      ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^
        (originalSupportedQDetData C E N hN).rank) /
    (ZLattice.covolume ((restrictionMiddle% originalMiddleVolumeLattice) C E
        (SheafOfModules.unit C.X.ringCatSheaf) ((restrictionUnit%) C)) volume /
      ZLattice.covolume (mixedEmbedding.integerLattice K) volume ^
        (originalSupportedUnitQDetData C E).rank) =
    (FractionalIdeal.absNorm
      (ActualRR.fractionalCoordinates (originalSupportedNormLineCanonicalLattice C E N hN) :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) /
      (∏ w : InfinitePlace K,
        (w (originalSupportedNormLineBasisChangeScalar C E N hN)) ^ w.mult) :=
  originalSupportedNormLineHaarFinite C
    ((restrictionLines% actualRRHorizontalCartier) C hregular hdim p hp)
    ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
    ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)

#print axioms actualRRRestrictionNormLineCanonicalLattice_readback
#print axioms actualRRRestrictionNormLineHaarFinite_readback
end ArithCoh.Faltings.RiemannRochConstruction
