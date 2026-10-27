import FaltingsRRActualOriginalAtlasStalkFamilyAt
import FaltingsRREquationCartierConeResolution
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! SOURCE ONLY / UNCOMPILED. The actual old ordered original atlas family
with the SAME frozen Green parameter lift appended. Both regularity and the
point ideal are derived here. The quotient augmentation is the literal
original ambient stalk quotient, not a residue-normalized isomorphism. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "greenResidueLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResiduePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (greenResidueLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (greenResidueLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (greenResidueLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => (greenResidueLines% actualRRPrimeNegative) C₀ p
local notation "Pp" => (greenResidueLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (greenResidueLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "dI[" q "]" => (greenResidueDatum% actualRRPrimeNegativePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dP[" q "]" => (greenResidueDatum% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "q[" j "]" => (greenResidueOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j


variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((greenResidueLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "dG" => (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
  (hConnected := hConnected)
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local instance frozenGreenEmbeddingClosed : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local notation "xj" => (q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
variable (k : C.regularImmersion.ι)
  (hk : complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) ((q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
variable (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))


local notation "B" => (Pσ).presheaf.stalk (iσ xj)
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "t" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW
local notation "tG" => actualRRFrozenGreenEquationGerm
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW

/-- Original equations first, prescribed actual frozen lift last. -/
def actualRRFrozenAppendedStalkEquationsAt : Fin (C.codimension+1) → B :=
  Fin.snoc f t

local notation "F" => actualRRFrozenAppendedStalkEquationsAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW

@[simp] theorem actualRRFrozenAppendedStalkEquationsAt_old (a : Fin C.codimension) :
    F a.castSucc = f a := by simp [actualRRFrozenAppendedStalkEquationsAt]

@[simp] theorem actualRRFrozenAppendedStalkEquationsAt_last :
    F (Fin.last C.codimension) = t := by simp [actualRRFrozenAppendedStalkEquationsAt]

/-- Regularity of the last equation is not assumed. Its image is tG,
which is already regular in the original curve stalk. -/
theorem actualRRFrozenAppendedStalkEquationsAt_regular (hW : IsAffineOpen W) :
    RegularEquationFamily (C.codimension+1) F := by
  change RegularEquationFamily C.codimension (fun a => F a.castSucc) ∧ _
  simp only [actualRRFrozenAppendedStalkEquationsAt_old,
    actualRRFrozenAppendedStalkEquationsAt_last]
  refine ⟨actualRRFrozenOriginalStalkEquationsAt_regular C hregular hdim w p hp j k hk, ?_⟩
  intro b hb
  rw [← familyIdeal, actualRRFrozenOriginalStalkEquationsAt_ideal
    C hregular hdim w p hp j k hk, RingHom.mem_ker] at hb ⊢
  have hprod : ((iσ).stalkMap xj) b * tG = 0 := by
    simpa only [map_mul,actualRRFrozenGreenAmbientStalkLift_image] using hb
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff
    (actualRRFrozenGreenEquationGerm_regular
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW)).mp hprod

/-- The SAME actual point ideal, not merely an abstract colength-one ideal. -/
theorem actualRRFrozenAppendedStalkEquationsAt_ideal (hW : IsAffineOpen W) :
    familyIdeal F = IsLocalRing.maximalIdeal B := by
  rw [familyIdeal, span_range_succ]
  simp only [actualRRFrozenAppendedStalkEquationsAt_old,
    actualRRFrozenAppendedStalkEquationsAt_last]
  rw [← familyIdeal,actualRRFrozenOriginalStalkEquationsAt_ideal
    C hregular hdim w p hp j k hk]
  exact actualRRFrozenGreenAmbientStalkLift_maximalIdeal
    C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW

/-- Quotient by the old equations is identified by the actual embedding
stalk map. The image of the last equation remains the prescribed tG. -/
def actualRRFrozenOldEquationQuotientIsoAt :
    (B ⧸ familyIdeal f) ≃+* (Xσ).presheaf.stalk xj :=
  (Ideal.quotientEquivOfEq
    (actualRRFrozenOriginalStalkEquationsAt_ideal C hregular hdim w p hp j k hk)).trans
    (((iσ).stalkMap xj).hom.quotientKerEquivOfSurjective ((iσ).stalkMap_surjective xj))

@[simp] theorem actualRRFrozenOldEquationQuotientIsoAt_mk (b : B) :
    actualRRFrozenOldEquationQuotientIsoAt C hregular hdim w p hp j k hk
      (Ideal.Quotient.mk (familyIdeal f) b) = ((iσ).stalkMap xj) b := by
  simp [actualRRFrozenOldEquationQuotientIsoAt]

@[simp] theorem actualRRFrozenOldEquationQuotientIsoAt_parameter :
    actualRRFrozenOldEquationQuotientIsoAt C hregular hdim w p hp j k hk
      (Ideal.Quotient.mk (familyIdeal f) t) = tG := by
  rw [actualRRFrozenOldEquationQuotientIsoAt_mk,
    actualRRFrozenGreenAmbientStalkLift_image]

/-- The literal appended Cartier-cone resolution. All recursive signs and
its quotient augmentation are inherited from the retained equation complex. -/
def actualRRFrozenAppendedStalkResolutionAt (hW : IsAffineOpen W) :=
  ArithCoh.Faltings.RRExtraEquation.appendedCartierConeProjectiveResolution F
    (actualRRFrozenAppendedStalkEquationsAt_regular
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW)

/-- Original point quotient, with no basis or scalar choice. -/
def actualRRFrozenAppendedPointQuotientIsoAt (hW : IsAffineOpen W) :
    (B ⧸ familyIdeal F) ≃+* (B ⧸ IsLocalRing.maximalIdeal B) :=
  Ideal.quotientEquivOfEq (actualRRFrozenAppendedStalkEquationsAt_ideal
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW)

@[simp] theorem actualRRFrozenAppendedPointQuotientIsoAt_mk (hW : IsAffineOpen W) (b : B) :
    actualRRFrozenAppendedPointQuotientIsoAt
      C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
      (Ideal.Quotient.mk (familyIdeal F) b) =
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b := rfl

end ArithCoh.Faltings.RiemannRochConstruction
