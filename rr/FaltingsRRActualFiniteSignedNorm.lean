import FaltingsRRActualFiniteSignedOrderedDownNorm
import FaltingsRRActualFiniteSignedOrderedUpNorm
import FaltingsRRActualFiniteSignedHorizontalNorm
import FaltingsRRActualFiniteSignedSuffixPointCore
import FaltingsRRActualFiniteSignedNormCore
import FaltingsRRActualFiniteSignedPointGreenNorm
import FaltingsOriginalKappaLambdaAssembly
import FaltingsRRActualPrimePositiveCancellation
import FaltingsRRActualVerticalFoldHead
import FaltingsPrimeHorizontalOrderedKernelIso
import RequestProject.Faltings.OriginalPrimeOrderedNormFamily
import OriginalPointUpPositivity
import RequestProject.Archimedean.ComplexPointInsertion.ActualOffSupportTensorMetric
import RequestProject.Archimedean.ComplexPointInsertion.ActualDoubleDownNorm
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology

/-! The original H0/H1 bridge is imported from its complete original-row owner
FaltingsOriginalKappaLambdaAssembly. No arbitrary norm on O(D), insertion isometry, or compatibility
square is an input, and no unproved local replacement is declared here.

Point-fibre metrics are the original Green tensor/inverse construction in
FaltingsRRActualFiniteSignedPointGreenNorm. Determinant norms below start with
one norm on lambda(O_X), and use the existing pointUpNorm/pointDownNorm and
original sheaf-induced determinant maps on the fixed signed tensor fold.
No Green order/cancellation theorem is reproved here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration
open scoped Classical TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
/- Reduce only the original signed-list cons and original integer factor.
The private identifiers are resolved before entering the simp whitelist. -/
local macro "actualFiniteSignedConsFrom" h:ident t:term : tactic => do
  let listId := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRFiniteSheafList)
  let integerId := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRIntegerPrimeSheaf)
  `(tactic| simpa only [$listId:ident, $h:ident, $integerId:ident] using $t:term)
local macro "actualCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalHead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "orderedIso%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "orderedNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPrimeOrderedNormFamily
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance : EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φ" => baseHom (complexFibreMap C σ)

/- Original-module private interfaces retained for all existing consumers.
The imported core keeps the same data and proof expressions. Its pull norm is
reducible so explicit simp-unfolds through this original private name retain
the same literal function. -/
private abbrev actualRRNormPacket (N : (complexFibre C σ).Modules) :=
  FiniteSignedNormCore.actualRRNormPacket C σ N

private abbrev actualRRPullNorm {M N : (complexFibre C σ).Modules}
    (e : pointLambda C σ M ≃ₗ[ℂ] pointLambda C σ N)
    (η : actualRRNormPacket C σ N) : actualRRNormPacket C σ M :=
  FiniteSignedNormCore.actualRRPullNorm C σ e η

private theorem actualRRPointDownNorm_pos
    (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)
    (hN : LocallyRankOne N)
    [FiniteDimensional ℂ (pointH C σ N 0)]
    [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ x, x ≠ 0 → 0 < ν x)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hκ : ∀ x, x ≠ 0 → 0 < κ x) :
    ∀ x, x ≠ 0 → 0 < pointDownNorm C σ p N hN ν κ x :=
  FiniteSignedNormCore.actualRRPointDownNorm_pos C σ p N hN ν hν κ hκ

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Apply the existing off-support tensor Green core to the literal suffix.
The requested point is excluded from the suffix, so no pole is discarded. -/
private abbrev actualRRDistinctSuffixPointCore
    (N : (complexFibre C σ).Modules)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val)) :
    (ss : List (ComplexRationalPoint C σ)) →
    (q : ComplexRationalPoint C σ) → (q ∉ ss) →
      InnerProductSpace.Core ℂ
        (GeometricComplexPointFibre (iteratedKernel (complexFibreMap C σ) N ss) q.val) :=
  FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore
    C σ hSmooth P A hConnected N cN

private abbrev actualRROrderedDownNorm
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (η : actualRRNormPacket C σ N) :
    (ss : List (ComplexRationalPoint C σ)) → ss.Nodup →
      actualRRNormPacket C σ (iteratedKernel (complexFibreMap C σ) N ss) :=
  FiniteSignedOrderedDownNorm.actualRROrderedDownNorm C σ hSmooth P A hConnected N hN cN η

private theorem actualRRNormEqMp_pos
    (Q R : (complexFibre C σ).Modules) (e : Q = R)
    (η : {ν : pointLambda C σ Q → ℝ //
      ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x})
    (hη : ∀ x, x ≠ 0 → 0 < η.val x) :
    ∀ x, x ≠ 0 → 0 <
      (Eq.mp (congrArg
        (fun M : (complexFibre C σ).Modules =>
          {ν : pointLambda C σ M → ℝ // ∀ (c : ℂ) y, ν (c • y) = ‖c‖ * ν y})
        e) η).val x :=
  FiniteSignedOrderedUpNorm.actualRRNormEqMp_pos C σ Q R e η hη

private theorem actualRRListUpNorm_pos
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (ss : List (FamilySection (complexFibreMap C σ)))
    (η : actualRRNormPacket C σ (iteratedKernel (complexFibreMap C σ) N ss))
    (κ : ∀ i : Fin ss.length,
      GeometricComplexPointFibre
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1))
        ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i).val → ℝ)
    (hκ : ∀ i x, x ≠ 0 → 0 < κ i x) :
    ∀ j x, x ≠ 0 → 0 <
      ((orderedNorm% primeHorizontalListUpNorm) C σ hSmooth N hN ss
        η.val η.property.1 κ j).val x :=
  FiniteSignedOrderedUpNorm.actualRRListUpNorm_pos C σ hSmooth N hN ss η κ hκ

private theorem actualRROrderedUpNorm_pos
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (η : actualRRNormPacket C σ
      (iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ)))
    (κ : ∀ i : Fin (primeHorizontalOrderedPoints C E σ).length,
      GeometricComplexPointFibre (iteratedKernel (complexFibreMap C σ) N
        ((primeHorizontalOrderedPoints C E σ).drop (i.val + 1)))
        ((primeHorizontalOrderedPoints C E σ)[i.val]).val → ℝ)
    (hκ : ∀ i x, x ≠ 0 → 0 < κ i x) :
    ∀ j x, x ≠ 0 → 0 <
      (primeHorizontalOrderedUpNorm C E σ hSmooth N hN η.val η.property.1 κ j).val x :=
  FiniteSignedOrderedUpNorm.actualRROrderedUpNorm_pos C σ hSmooth E N hN η κ hκ

private abbrev actualRROrderedUpNorm
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (η : actualRRNormPacket C σ
      (iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ))) :
    actualRRNormPacket C σ N :=
  FiniteSignedOrderedUpNorm.actualRROrderedUpNorm C σ hSmooth P A hConnected E N hN cN η

section ActualSigned
variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (actualLines% actualRRPrime) C
local notation "Tail[" d "," ps "]" => (actualLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "Pow[" p "," s "," n "]" => (actualLines% actualRRPrimePower) C hregular hdim p s n

private abbrev actualRRHorizontalNegativeNorm
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (M : C.X.Modules) (hM : LocallyRankOne M)
    (cM : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre (complexLine C σ M) q.val))
    (η : actualRRNormPacket C σ (complexLine C σ M)) :
    actualRRNormPacket C σ (complexLine C σ
      (sheafTensor ((actualLines% actualRRPrimeNegative) C p) M)) :=
  FiniteSignedHorizontalNorm.actualRRHorizontalNegativeNorm C σ hSmooth P A hConnected hregular hdim p hp M hM cM η

private abbrev actualRRHorizontalPositiveNorm
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (M : C.X.Modules) (hM : LocallyRankOne M)
    (cB : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre
        (complexLine C σ (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) M)) q.val))
    (η : actualRRNormPacket C σ (complexLine C σ M)) :
    actualRRNormPacket C σ (complexLine C σ
      (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) M)) :=
  FiniteSignedHorizontalNorm.actualRRHorizontalPositiveNorm C σ hSmooth P A hConnected hregular hdim p hp M hM cB η

private abbrev actualRRHorizontalPowerTailNorm
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (positive : Bool) (d : Prime →₀ ℤ) (ps : List Prime)
    (η : actualRRNormPacket C σ (complexLine C σ (Tail[d,ps]))) :
    (n : ℕ) → actualRRNormPacket C σ
      (complexLine C σ (sheafTensor (Pow[p,positive,n]) (Tail[d,ps]))) :=
  FiniteSignedHorizontalNorm.actualRRHorizontalPowerTailNorm C σ hSmooth P A hConnected hregular hdim p hp positive d ps η


variable
  (ν0 : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ (c : ℂ) x, ν0 (c • x) = ‖c‖ * ν0 x)
  (hν0Pos : ∀ x, x ≠ 0 → 0 < ν0 x)

/-- The fixed finite list, not a freely chosen family indexed by divisors.
Every vertical integer factor uses its accepted original whole-factor unit
iso. Every horizontal integer factor uses the literal signed power above. -/
private def actualRRFiniteSignedNormList (d : Prime →₀ ℤ) :
    (ps : List Prime) → actualRRNormPacket C σ (complexLine C σ (Tail[d,ps]))
  | [] => ⟨ν0, hν0Hom, hν0Pos⟩
  | p :: ps =>
      let η := actualRRFiniteSignedNormList d ps
      if hp : (C.f p.1).asIdeal = ⊥ then
        match h : d p with
        | .ofNat n => by
            actualFiniteSignedConsFrom h
              (actualRRHorizontalPowerTailNorm C σ hSmooth P A hConnected hregular hdim
                p hp true d ps η n)
        | .negSucc n => by
            actualFiniteSignedConsFrom h
              (actualRRHorizontalPowerTailNorm C σ hSmooth P A hConnected hregular hdim
                p hp false d ps η (n + 1))
      else actualRRPullNorm C σ
        (determinantEquiv (φ)
          ((verticalHead% actualRRFiniteSheafList_vertical_consPullbackIso)
            C hregular hdim σ d p hp ps)) η

/-- The requested finite part of the actual all-D determinant norm. Infinite
scaling is deliberately a separate literal multiplication by the native
Euler exponent; the underlying line here is the actual fixed O(D). -/
def actualRRFiniteSignedNorm (d : Prime →₀ ℤ) :
    pointLambda C σ (complexLine C σ (Tail[d,d.support.toList])) → ℝ :=
  (actualRRFiniteSignedNormList C σ hSmooth P A hConnected hregular hdim
    ν0 hν0Hom hν0Pos d d.support.toList).val

theorem actualRRFiniteSignedNorm_smul (d : Prime →₀ ℤ) (c : ℂ) x :
    actualRRFiniteSignedNorm C σ hSmooth P A hConnected hregular hdim ν0 hν0Hom hν0Pos d
      (c • x) = ‖c‖ *
      actualRRFiniteSignedNorm C σ hSmooth P A hConnected hregular hdim ν0 hν0Hom hν0Pos d x :=
  (actualRRFiniteSignedNormList C σ hSmooth P A hConnected hregular hdim
    ν0 hν0Hom hν0Pos d d.support.toList).property.1 c x

theorem actualRRFiniteSignedNorm_pos (d : Prime →₀ ℤ) x (hx : x ≠ 0) :
    0 < actualRRFiniteSignedNorm C σ hSmooth P A hConnected hregular hdim
      ν0 hν0Hom hν0Pos d x :=
  (actualRRFiniteSignedNormList C σ hSmooth P A hConnected hregular hdim
    ν0 hν0Hom hν0Pos d d.support.toList).property.2 x hx

#print axioms actualRRNormEqMp_pos
#print axioms actualRRListUpNorm_pos
#print axioms actualRROrderedUpNorm_pos
#print axioms arithmeticOriginalTwistDownOrderedPointLambdaEquiv
#print axioms actualRRFiniteSignedNorm
#print axioms actualRRFiniteSignedNorm_smul
#print axioms actualRRFiniteSignedNorm_pos
end ActualSigned
end ArithCoh.Faltings.RiemannRochConstruction
