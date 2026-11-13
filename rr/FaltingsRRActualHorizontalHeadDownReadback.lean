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
open Lean Elab Tactic Meta in
/-- Close the goal with a term whose agreement with the goal is checked by the
kernel only (the elaborator's unifier is skipped for the final comparison). -/
elab "kernel_exact " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "kernel_exact: term has metavariables"
  g.assign e
  replaceMainGoal []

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

omit [IsIntegral C.X] in
private theorem pullTransVal {M N L : (complexFibre C σ).Modules}
    (e : pointLambda C σ M ≃ₗ[ℂ] pointLambda C σ N)
    (k : pointLambda C σ M ≃ₗ[ℂ] pointLambda C σ L)
    (η : (headNorm% actualRRNormPacket) C σ N) (x : pointLambda C σ M) :
    ((headNorm% actualRRPullNorm) C σ e η).val x =
      ((headNorm% actualRRPullNorm) C σ (k.symm.trans e) η).val (k x) := by
  show η.val (e x) = η.val ((k.symm.trans e) (k x))
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

omit [IsIntegral C.X] in
private theorem downUpVal
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (N : (complexFibre C σ).Modules) (hN₁ hN₂ : LocallyRankOne N)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (η : (headNorm% actualRRNormPacket) C σ
      (iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ)))
    (y : pointLambda C σ
      (iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ))) :
    ((headNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN₁ cN
      ((headNorm% actualRROrderedUpNorm) C σ hSmooth P A hConnected E N hN₂ cN η)
      (primeHorizontalOrderedPoints C E σ)
      ((headOrdered% primeHorizontalOrderedPoints_nodup) C E σ)).val y = η.val y := by
  rw [actualRROrderedDownNorm_up C σ hSmooth P A hConnected E N hN₁ cN]

set_option maxHeartbeats 1000000 in
private theorem posDownVal (p : Prime) (hp : (C.f p.1).asIdeal = ⊥)
    [IsIntegral ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).D]
    (M : C.X.Modules) (hM : LocallyRankOne M)
    (cB : ∀ q : ComplexRationalPoint C σ, InnerProductSpace.Core ℂ (GeometricComplexPointFibre
      (complexLine C σ (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p) M)) q.val))
    (η : (headNorm% actualRRNormPacket) C σ (complexLine C σ M))
    (hS : LocallyRankOne
      (complexLine C σ (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p) M)))
    (y : pointLambda C σ (iteratedKernel (complexFibreMap C σ)
      (complexLine C σ (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p) M))
      (primeHorizontalOrderedPoints C ((headLines% actualRRHorizontalCartier) C hregular hdim p hp) σ))) :
    ((headNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected
      (complexLine C σ (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p) M)) hS cB
      (FiniteSignedHorizontalNorm.actualRRHorizontalPositiveNorm C σ hSmooth P A hConnected
        hregular hdim p hp M hM cB η)
      (primeHorizontalOrderedPoints C ((headLines% actualRRHorizontalCartier) C hregular hdim p hp) σ)
      ((headOrdered% primeHorizontalOrderedPoints_nodup) C _ σ)).val y =
    ((headNorm% actualRRPullNorm) C σ
      ((arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ
        ((headLines% actualRRHorizontalCartier) C hregular hdim p hp)
        (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p) M)
        (sheafTensor_locallyRankOne _ M
          ((headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM)).symm.trans
        (determinantEquiv (φ) ((PB).mapIso
          ((headCancel% actualRRPositiveCancellation) C hregular hdim p M hM)))) η).val y := by
  kernel_exact downUpVal C σ hSmooth P A hConnected
    ((headLines% actualRRHorizontalCartier) C hregular hdim p hp) _ hS
    (pullback_locallyRankOne (complexFibreι C σ) _
      (sheafTensor_locallyRankOne _ M
        ((headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM)) cB
    ((headNorm% actualRRPullNorm) C σ
      ((arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ
        ((headLines% actualRRHorizontalCartier) C hregular hdim p hp)
        (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p) M)
        (sheafTensor_locallyRankOne _ M
          ((headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM)).symm.trans
        (determinantEquiv (φ) ((PB).mapIso
          ((headCancel% actualRRPositiveCancellation) C hregular hdim p M hM)))) η) y

set_option maxHeartbeats 1000000 in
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
  cases positive with
  | false =>
      intro E N hN ηA ηB ηK x
      dsimp only [E, ηA, ηK, ηB, N, actualRRHorizontalHeadLowerPacket,
        actualRRHorizontalHeadLowerPacketFalse, actualRRHorizontalHeadUpperPacket,
        actualRRHorizontalHeadUpperLine]
  | true =>
      intro E N hN ηA ηB ηK x
      dsimp (config := { proj := false }) only [E, ηA, ηK, ηB, N,
        actualRRHorizontalHeadLowerPacket,
        actualRRHorizontalHeadLowerPacketTrue, actualRRHorizontalHeadUpperPacket,
        actualRRHorizontalHeadUpperPacketTrue, actualRRHorizontalHeadUpperLine]
      letI : IsIntegral ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).D :=
        (headLines% actualRRPrimeClosure_isIntegral) C p
      refine (pullTransVal C σ _ (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ
          ((headLines% actualRRHorizontalCartier) C hregular hdim p hp)
          (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p)
            (sheafTensor (Pow[p,true,n]) (Tail[d,ps]))) (sheafTensor_locallyRankOne _ _
            ((headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
            (sheafTensor_locallyRankOne _ _
              ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
              ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))) _ _).trans ?_
      kernel_exact (posDownVal C hregular hdim σ hSmooth P A hConnected p hp
        (sheafTensor (Pow[p,true,n]) (Tail[d,ps]))
        (sheafTensor_locallyRankOne _ _
          ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
          ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))
        (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected p true d ps n)
        (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp true d ps n)
        (complexLine_locallyRankOne C σ _ hN)
        (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ
          ((headLines% actualRRHorizontalCartier) C hregular hdim p hp) (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p)
            (sheafTensor (Pow[p,true,n]) (Tail[d,ps]))) hN x)).symm

end Pointwise
end ArithCoh.Faltings.RiemannRochConstruction
