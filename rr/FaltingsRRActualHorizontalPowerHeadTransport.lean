import FaltingsRRActualHorizontalHeadHaar
import FaltingsRRActualHaarChiIsoTransport

/-! Source-only exact signed-power chi carrier transport. No tests.
Only the existing arithmetic sheaf-iso Haar-chi transport is applied to the
SAME finite06 associator, cancellation and ideal/twistDown maps. This theorem
does not assert the remaining norm-product/finiteE equation. -/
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


/-- Original Haar chi of the computed packet at one literal signed power. -/
def actualRRHorizontalPowerTailChi
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) : ℝ :=
  let M := sheafTensor (Pow[p,positive,n]) (Tail[d,ps])
  let hM := sheafTensor_locallyRankOne _ _
    ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n)
    ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)
  (headHaar% originalPointNormHaarChi) C M hM
    (fun w => (actualRRHorizontalPowerTailPacket C hregular hdim w.embedding hSmooth
      (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w)
      p hp positive d ps n).val)

/-- The original row's signed orientation is precisely the power successor
orientation. This is an arithmetic sheaf-iso calculation, not a norm-isometry
hypothesis or an equality between independently ordered divisor norms. -/
theorem actualRRHorizontalPowerTailChi_head
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
    let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
    let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
    let ηA := fun w : InfinitePlace K => actualRRHorizontalHeadLowerPacket
      C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
        (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
    let ηB := fun w : InfinitePlace K => actualRRHorizontalHeadUpperPacket
      C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
        (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
    actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos p hp positive d ps (n + 1) -
      actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos p hp positive d ps n =
    (if positive then (1 : ℝ) else -1) *
      ((headHaar% originalPointNormHaarChi) C N hN (fun w => (ηB w).val) -
       (headHaar% originalPointNormHaarChi) C (twistDown E.ι N)
         (locallyRankOne_twistDown E.ι N E.cartier hN) (fun w => (ηA w).val)) := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  let T := Tail[d,ps]
  let hT := (headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
  let R := Pow[p,positive,n]
  let hR := (headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n
  let M := sheafTensor R T
  let hM := sheafTensor_locallyRankOne R T hR hT
  let η := fun w : InfinitePlace K => actualRRHorizontalPowerTailPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
  cases positive with
  | true =>
      let Q := (headLines% actualRRPrimePositive) C hregular hdim p
      let hQ := (headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
      let N := sheafTensor Q M
      let hN := sheafTensor_locallyRankOne Q M hQ hM
      let J := tensorAssocLineIso Q R T hQ hR hT
      let S := sheafTensor (Pow[p,true,n+1]) T
      let hS := sheafTensor_locallyRankOne _ T
        ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true (n+1)) hT
      let ηB := fun w : InfinitePlace K => actualRRHorizontalHeadUpperPacket
        C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
          (ν0 w) (hν0Hom w) (hν0Pos w) p hp true d ps n
      let ηA := fun w : InfinitePlace K => actualRRHorizontalHeadLowerPacket
        C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
          (ν0 w) (hν0Hom w) (hν0Pos w) p hp true d ps n
      have hAssoc := originalPointNormHaarChi_arithmeticIso C S N hS hN J
        (fun w => (ηB w).val) (fun w => (ηB w).property.1) (fun w => (ηB w).property.2)
      have hCancel := originalPointNormHaarChi_arithmeticIso C (twistDown E.ι N) M
        (locallyRankOne_twistDown E.ι N E.cartier hN) hM
        ((headCancel% actualRRPositiveCancellation) C hregular hdim p M hM)
        (fun w => (η w).val) (fun w => (η w).property.1) (fun w => (η w).property.2)
      change actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos p hp true d ps (n+1) =
        (headHaar% originalPointNormHaarChi) C N hN (fun w => (ηB w).val) at hAssoc
      change (headHaar% originalPointNormHaarChi) C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) (fun w => (ηA w).val) =
        actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp true d ps n at hCancel
      change actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp true d ps (n+1) -
        actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp true d ps n =
        1 * ((headHaar% originalPointNormHaarChi) C N hN (fun w => (ηB w).val) -
          (headHaar% originalPointNormHaarChi) C (twistDown E.ι N)
            (locallyRankOne_twistDown E.ι N E.cartier hN) (fun w => (ηA w).val))
      rw [one_mul]
      linarith only [hAssoc, hCancel]
  | false =>
      let I := (headLines% actualRRPrimeNegative) C p
      let hI := (headLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
      let B := sheafTensor I M
      let hB := sheafTensor_locallyRankOne I M hI hM
      let J := tensorAssocLineIso I R T hI hR hT
      let S := sheafTensor (Pow[p,false,n+1]) T
      let hS := sheafTensor_locallyRankOne _ T
        ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false (n+1)) hT
      let ηA := fun w : InfinitePlace K => actualRRHorizontalHeadLowerPacket
        C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
          (ν0 w) (hν0Hom w) (hν0Pos w) p hp false d ps n
      let ηI := fun w : InfinitePlace K =>
        (headNorm% actualRRHorizontalNegativeNorm) C w.embedding hSmooth
          (P w) (A w) (hConnected w) hregular hdim p hp M hM
          (actualRRPrimePowerTailPointCore C hregular hdim w.embedding hSmooth
            (P w) (A w) (hConnected w) p false n d ps) (η w)
      have hAssoc := originalPointNormHaarChi_arithmeticIso C S B hS hB J
        (fun w => (ηI w).val) (fun w => (ηI w).property.1) (fun w => (ηI w).property.2)
      have hIdeal := originalPointNormHaarChi_arithmeticIso C B (twistDown E.ι M) hB
        (locallyRankOne_twistDown E.ι M E.cartier hM) (twistDownIdealTensorIso E.ι M hM)
        (fun w => (ηA w).val) (fun w => (ηA w).property.1) (fun w => (ηA w).property.2)
      change actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos p hp false d ps (n+1) =
        (headHaar% originalPointNormHaarChi) C B hB (fun w => (ηI w).val) at hAssoc
      change (headHaar% originalPointNormHaarChi) C B hB (fun w => (ηI w).val) =
        (headHaar% originalPointNormHaarChi) C (twistDown E.ι M)
          (locallyRankOne_twistDown E.ι M E.cartier hM) (fun w => (ηA w).val) at hIdeal
      change actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp false d ps (n+1) -
        actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp false d ps n =
        (-1) * ((headHaar% originalPointNormHaarChi) C M hM (fun w => (η w).val) -
          (headHaar% originalPointNormHaarChi) C (twistDown E.ι M)
            (locallyRankOne_twistDown E.ι M E.cartier hM) (fun w => (ηA w).val))
      rw [neg_one_mul]
      have hOld : actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp false d ps n =
          (headHaar% originalPointNormHaarChi) C M hM (fun w => (η w).val) := rfl
      linarith only [hAssoc, hIdeal, hOld]
end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
