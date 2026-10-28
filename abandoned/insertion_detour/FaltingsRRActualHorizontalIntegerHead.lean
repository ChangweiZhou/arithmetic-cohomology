import FaltingsRRActualHorizontalFullInsertion
import FaltingsRRActualHaarChiIsoTransport

/-! SOURCE ONLY / UNCOMPILED. The whole integer horizontal head of the
actual finite06 list, not an independently chosen signed norm. Its exact
head restriction degrees and independent b_E remain visible for adjunction. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration ArithCoh.SerreLambda
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "headLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headFiniteReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (headLines% actualRRPrime) C
local notation "Tail[" d "," ps "]" =>
  (headLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "Pow[" p "," s "," n "]" =>
  (headLines% actualRRPrimePower) C hregular hdim p s n

section AllPlaces
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding
    (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)


/-- The power-zero packet is the actual tail packet through the original
left unit iso, including the native original H0/H1 lattice transport. -/
theorem actualRRHorizontalPowerTailChi_zero
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) :
    actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
      p hp positive d ps 0 =
    (headHaar% originalPointNormHaarChi) C (Tail[d,ps])
      ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)
      (fun w => ((headNorm% actualRRFiniteSignedNormList) C w.embedding hSmooth
        (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w) d ps).val) := by
  let hT := (headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
  let η := fun w : InfinitePlace K => (headNorm% actualRRFiniteSignedNormList)
    C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim
      (ν0 w) (hν0Hom w) (hν0Pos w) d ps
  have h := originalPointNormHaarChi_arithmeticIso C
    (sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) (Tail[d,ps])) (Tail[d,ps])
    (sheafTensor_locallyRankOne _ _ ((headLines% actualRRUnit_locallyRankOne) C) hT) hT
    (sheafTensorLeftUnitIso (Tail[d,ps]))
    (fun w => (η w).val) (fun w => (η w).property.1) (fun w => (η w).property.2)
  exact h

/-- Whole integer head, on the SAME actual original finite sheaf list and
its computed packet. The sign is a case split of the existing integer
coefficient, and no support reordering occurs. -/
theorem actualRRHorizontalListHead_full
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    (d : Prime →₀ ℤ) (ps : List Prime) :
    let χ := fun qs : List Prime => (headHaar% originalPointNormHaarChi) C (Tail[d,qs])
      ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d qs)
      (fun w => ((headNorm% actualRRFiniteSignedNormList) C w.embedding hSmooth
        (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w) d qs).val)
    let positive := match d p with | .ofNat _ => true | .negSucc _ => false
    let n := (d p).natAbs
    χ (p :: ps) - χ ps = (if positive then (1 : ℝ) else -1) *
      ((∑ k ∈ Finset.range n, (actualRRHorizontalHeadRestrictionLine
          C hregular hdim hSmooth P A hConnected p hp positive d ps k).arakelovDegree) +
        (n : ℝ) * actualRRHorizontalConstant C hregular hdim hSmooth P A hConnected p hp) := by
  cases hz : d p with
  | ofNat n =>
      have h := actualRRHorizontalPowerTailChi_full_power C hregular hdim hSmooth
        P A hConnected ν0 hν0Hom hν0Pos p hp true d ps n
      rw [actualRRHorizontalPowerTailChi_zero] at h
      simpa only [hz, Int.natAbs_ofNat, Bool.true_eq, if_true,
        actualRRHorizontalPowerTailChi, actualRRHorizontalPowerTailPacket,
        headLines% actualRRFiniteSheafList, headLines% actualRRIntegerPrimeSheaf,
        headNorm% actualRRFiniteSignedNormList, dif_pos hp] using h
  | negSucc n =>
      have h := actualRRHorizontalPowerTailChi_full_power C hregular hdim hSmooth
        P A hConnected ν0 hν0Hom hν0Pos p hp false d ps (n+1)
      rw [actualRRHorizontalPowerTailChi_zero] at h
      simpa only [hz, Int.natAbs_negSucc, Bool.false_eq, if_false,
        actualRRHorizontalPowerTailChi, actualRRHorizontalPowerTailPacket,
        headLines% actualRRFiniteSheafList, headLines% actualRRIntegerPrimeSheaf,
        headNorm% actualRRFiniteSignedNormList, dif_pos hp] using h
end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
