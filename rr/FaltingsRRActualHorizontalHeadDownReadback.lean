import FaltingsRRActualHorizontalHeadHaar
import FaltingsRRActualOrderedNormCancellationApplication

/-! SOURCE ONLY / UNCOMPILED. Exact finite06 packet readback. -/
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

section Pointwise
variable (σ : K →+* ℂ)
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
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (ν0 : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ (c : ℂ) x, ν0 (c • x) = ‖c‖ * ν0 x)
  (hν0Pos : ∀ x, x ≠ 0 → 0 < ν0 x)

/-- The actual lower packet is the existing downward recursion applied to
its actual upper packet, through the SAME original arithmetic κ determinant
map. For the positive case this is the existing pointUp/down inverse law
applied to the exact fin09 recursion; the original cancellation iso then
cancels literally. No norm compatibility is supplied as a premise. -/
theorem actualRRHorizontalHeadLowerPacket_down
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
    letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
    let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
    let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
    let ηA := actualRRHorizontalHeadLowerPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp positive d ps n
    let ηB := actualRRHorizontalHeadUpperPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp positive d ps n
    let ηK := (headNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected
      (complexLine C σ N) (complexLine_locallyRankOne C σ N hN)
      (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
        p positive d ps n) ηB (primeHorizontalOrderedPoints C E σ)
      ((headOrdered% primeHorizontalOrderedPoints_nodup) C E σ)
    ∀ x, ηA.val x = ηK.val
      (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E N hN x) := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  let M := sheafTensor (Pow[p,positive,n]) (Tail[d,ps])
  let hM := sheafTensor_locallyRankOne _ _
    ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n)
    ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)
  cases positive with
  | false => intro x; rfl
  | true =>
      let N := actualRRHorizontalHeadUpperLine C hregular hdim p true d ps n
      let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p true d ps n
      let J := (PB).mapIso ((headCancel% actualRRPositiveCancellation)
        C hregular hdim p M hM)
      let k := arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E N hN
      let η := actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
        ν0 hν0Hom hν0Pos p hp true d ps n
      let ηK := (headNorm% actualRRPullNorm) C σ
        (k.symm.trans (determinantEquiv φ J)) η
      have hc := actualRROrderedDownNorm_up C σ hSmooth P A hConnected E
        (complexLine C σ N) (complexLine_locallyRankOne C σ N hN)
        (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
          p true d ps n) ηK
      intro x
      change η.val (determinantEquiv φ J x) =
        ((headNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected
          (complexLine C σ N) (complexLine_locallyRankOne C σ N hN)
          (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
            p true d ps n)
          ((headNorm% actualRROrderedUpNorm) C σ hSmooth P A hConnected E
            (complexLine C σ N) (complexLine_locallyRankOne C σ N hN)
            (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
              p true d ps n) ηK)
          (primeHorizontalOrderedPoints C E σ)
          ((headOrdered% primeHorizontalOrderedPoints_nodup) C E σ)).val (k x)
      rw [hc]
      simp only [ηK, headNorm% actualRRPullNorm, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply]

end Pointwise
end ArithCoh.Faltings.RiemannRochConstruction
