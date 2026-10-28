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

/-! Pointwise equation lemmas for the literal successor packets. Each generic
lemma only identifies the determinant transport written with the instance
constants of the defining module with the one used by
`originalPointNormHaarChi_arithmeticIso`; the concrete lemmas are then exact
instances of them, so no large definitional unfolding is needed. -/
section PointwiseFSHN
variable (σ : K →+* ℂ)
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
local notation "PBs" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φs" => baseHom (complexFibreMap C σ)

omit [IsIntegral C.X] in
private theorem actualRRDetPullFSHN (i2 : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}))
    (L L' : C.X.Modules) (J : L ≅ L') (ν : pointLambda C σ ((PBs).obj L') → ℝ) :
    (fun x : pointLambda C σ (complexLine C σ L) =>
      ν (@DFunLike.coe (pointLambda C σ (complexLine C σ L) ≃ₗ[ℂ] pointLambda C σ ((PBs).obj L'))
        _ _ _ (@determinantEquiv _
          (instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm C σ)
          (φs) _ _ ((PBs).mapIso J)) x)) =
    (fun x => ν (@determinantEquiv _ i2 (φs) _ _ ((PBs).mapIso J) x)) := rfl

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

/-- Positive successor packet: the literal associator pullback of the head upper packet. -/
private theorem actualRRPowerTailPacket_succ_true (i2 : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}))
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp true d ps (Nat.succ n)).val =
    fun x => (actualRRHorizontalHeadUpperPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp true d ps n).val
      (@determinantEquiv _ i2 (φs) _ _
        ((PBs).mapIso (X := sheafTensor (Pow[p,true,n+1]) (Tail[d,ps])) (tensorAssocLineIso ((headLines% actualRRPrimePositive) C hregular hdim p)
            (Pow[p,true,n]) (Tail[d,ps]) ((headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
            ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
            ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))) x) :=
  actualRRDetPullFSHN C σ i2 (sheafTensor (Pow[p,true,n+1]) (Tail[d,ps]))
    (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p) (sheafTensor (Pow[p,true,n]) (Tail[d,ps]))) (tensorAssocLineIso ((headLines% actualRRPrimePositive) C hregular hdim p)
            (Pow[p,true,n]) (Tail[d,ps]) ((headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
            ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
            ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))
    (actualRRHorizontalHeadUpperPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp true d ps n).val

/-- Negative successor packet: the literal associator pullback of the negative step. -/
private theorem actualRRPowerTailPacket_succ_false (i2 : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}))
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp false d ps (Nat.succ n)).val =
    fun x => ((headNorm% actualRRHorizontalNegativeNorm) C σ hSmooth P A hConnected hregular hdim
        p hp (sheafTensor (Pow[p,false,n]) (Tail[d,ps]))
        (sheafTensor_locallyRankOne _ _
          ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
          ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))
        (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n d ps)
        (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp false d ps n)).val
      (@determinantEquiv _ i2 (φs) _ _
        ((PBs).mapIso (X := sheafTensor (Pow[p,false,n+1]) (Tail[d,ps])) (tensorAssocLineIso ((headLines% actualRRPrimeNegative) C p)
            (Pow[p,false,n]) (Tail[d,ps]) ((headLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
            ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
            ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))) x) :=
  actualRRDetPullFSHN C σ i2 (sheafTensor (Pow[p,false,n+1]) (Tail[d,ps]))
    (sheafTensor ((headLines% actualRRPrimeNegative) C p) (sheafTensor (Pow[p,false,n]) (Tail[d,ps])))
    (tensorAssocLineIso ((headLines% actualRRPrimeNegative) C p)
            (Pow[p,false,n]) (Tail[d,ps]) ((headLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
            ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
            ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))
    ((headNorm% actualRRHorizontalNegativeNorm) C σ hSmooth P A hConnected hregular hdim
        p hp (sheafTensor (Pow[p,false,n]) (Tail[d,ps]))
        (sheafTensor_locallyRankOne _ _
          ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
          ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))
        (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n d ps)
        (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp false d ps n)).val

set_option maxHeartbeats 1000000 in
/-- Negative lower packet: the literal ideal-tensor pullback of the negative step. -/
private theorem actualRRNegativeNorm_ideal (i2 : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}))
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    ((headNorm% actualRRHorizontalNegativeNorm) C σ hSmooth P A hConnected hregular hdim
        p hp (sheafTensor (Pow[p,false,n]) (Tail[d,ps])) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))
        (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n d ps)
        (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
          ν0 hν0Hom hν0Pos p hp false d ps n)).val =
    fun x => (actualRRHorizontalHeadLowerPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp false d ps n).val
      (@determinantEquiv _ i2 (φs) _ _ ((PBs).mapIso (X := (sheafTensor ((headLines% actualRRPrimeNegative) C p) (sheafTensor (Pow[p,false,n]) (Tail[d,ps])))) (Y := (twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι (actualRRHorizontalHeadUpperLine C hregular hdim p false d ps n))) (twistDownIdealTensorIso ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι (sheafTensor (Pow[p,false,n]) (Tail[d,ps])) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))) x) := rfl
end PointwiseFSHN

section PointwiseHead
variable (σ : K →+* ℂ)
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualHorizontalHeadHaar
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualHorizontalHeadHaar
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualHorizontalHeadHaar
local notation "PBs" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φs" => baseHom (complexFibreMap C σ)

omit [IsIntegral C.X] in
private theorem actualRRDetPullHead (i2 : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}))
    (L L' : C.X.Modules) (J : L ≅ L') (ν : pointLambda C σ ((PBs).obj L') → ℝ) :
    (fun x : pointLambda C σ (complexLine C σ L) =>
      ν (@DFunLike.coe (pointLambda C σ (complexLine C σ L) ≃ₗ[ℂ] pointLambda C σ ((PBs).obj L'))
        _ _ _ (@determinantEquiv _
          (instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualHorizontalHeadHaar C σ)
          (φs) _ _ ((PBs).mapIso J)) x)) =
    (fun x => ν (@determinantEquiv _ i2 (φs) _ _ ((PBs).mapIso J) x)) := rfl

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

/-- Positive lower packet: the literal cancellation pullback of the power packet. -/
private theorem actualRRHeadLowerPacket_true (i2 : HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}))
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    (actualRRHorizontalHeadLowerPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp true d ps n).val =
    fun x => (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp true d ps n).val
      (@determinantEquiv _ i2 (φs) _ _
        ((PBs).mapIso (X := twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι
          (actualRRHorizontalHeadUpperLine C hregular hdim p true d ps n)) ((headCancel% actualRRPositiveCancellation) C hregular hdim p
          (sheafTensor (Pow[p,true,n]) (Tail[d,ps]))
          (sheafTensor_locallyRankOne _ _
            ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
            ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))) x) :=
  actualRRDetPullHead C σ i2 (twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι
    (actualRRHorizontalHeadUpperLine C hregular hdim p true d ps n)) _ ((headCancel% actualRRPositiveCancellation) C hregular hdim p
          (sheafTensor (Pow[p,true,n]) (Tail[d,ps]))
          (sheafTensor_locallyRankOne _ _
            ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
            ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))
    (actualRRHorizontalPowerTailPacket C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp true d ps n).val
end PointwiseHead


section ArithCorollary
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedNorm
omit [IsIntegral C.X] in
/-- `originalPointNormHaarChi_arithmeticIso` for packets typed with the instance
constants of the finite signed norm module. -/
private theorem actualRRArithIsoNorm (S N : C.X.Modules) (hS : LocallyRankOne S)
    (hN : LocallyRankOne N) (J : S ≅ N)
    (η : ∀ w : InfinitePlace K, FiniteSignedNormCore.actualRRNormPacket C w.embedding
      (complexLine C w.embedding N)) :
    (headHaar% originalPointNormHaarChi) C S hS (fun w x => (η w).val
      (determinantEquiv (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J) x)) =
    (headHaar% originalPointNormHaarChi) C N hN (fun w => (η w).val) :=
  originalPointNormHaarChi_arithmeticIso C S N hS hN J (fun w => (η w).val)
    (fun w => (η w).property.1) (fun w => (η w).property.2)
end ArithCorollary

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

set_option maxHeartbeats 1000000 in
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
  cases positive with
  | true =>
      intro E N hN ηA ηB
      have hAssoc := actualRRArithIsoNorm C (sheafTensor (Pow[p,true,n+1]) (Tail[d,ps])) (sheafTensor ((headLines% actualRRPrimePositive) C hregular hdim p) (sheafTensor (Pow[p,true,n]) (Tail[d,ps]))) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true (n+1)) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))
        (tensorAssocLineIso ((headLines% actualRRPrimePositive) C hregular hdim p) (Pow[p,true,n]) (Tail[d,ps]) ((headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)) (fun w : InfinitePlace K => actualRRHorizontalHeadUpperPacket
          C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) p hp true d ps n)
      have k1 := funext fun w : InfinitePlace K =>
        actualRRPowerTailPacket_succ_true C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) (instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedNorm C w.embedding) p hp d ps n
      have hUpper : actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos p hp true d ps (Nat.succ n) =
          (headHaar% originalPointNormHaarChi) C N hN (fun w => (ηB w).val) :=
        (congrArg ((headHaar% originalPointNormHaarChi) C (sheafTensor (Pow[p,true,n+1]) (Tail[d,ps])) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true (n+1)) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))) k1).trans hAssoc
      have hCancel := actualRRArithIsoNorm C (twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι (actualRRHorizontalHeadUpperLine C hregular hdim p true d ps n)) (sheafTensor (Pow[p,true,n]) (Tail[d,ps])) (locallyRankOne_twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι (actualRRHorizontalHeadUpperLine C hregular hdim p true d ps n) ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).cartier (actualRRHorizontalHeadUpperLine_rank C hregular hdim p true d ps n)) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))
        ((headCancel% actualRRPositiveCancellation) C hregular hdim p (sheafTensor (Pow[p,true,n]) (Tail[d,ps])) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))) (fun w : InfinitePlace K => (actualRRHorizontalPowerTailPacket C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) p hp true d ps n))
      have k3 := funext fun w : InfinitePlace K =>
        actualRRHeadLowerPacket_true C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) (instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedNorm C w.embedding) p hp d ps n
      have hLower : (headHaar% originalPointNormHaarChi) C (twistDown E.ι N)
          (locallyRankOne_twistDown E.ι N E.cartier hN) (fun w => (ηA w).val) =
          actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos p hp true d ps n :=
        (congrArg ((headHaar% originalPointNormHaarChi) C (twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι (actualRRHorizontalHeadUpperLine C hregular hdim p true d ps n)) (locallyRankOne_twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι (actualRRHorizontalHeadUpperLine C hregular hdim p true d ps n) ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).cartier (actualRRHorizontalHeadUpperLine_rank C hregular hdim p true d ps n))) k3).trans hCancel
      show actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos p hp true d ps (Nat.succ n) - _ = _
      rw [if_pos rfl]
      linarith only [hUpper, hLower]
  | false =>
      intro E N hN ηA ηB
      have hAssoc := actualRRArithIsoNorm C (sheafTensor (Pow[p,false,n+1]) (Tail[d,ps])) (sheafTensor ((headLines% actualRRPrimeNegative) C p) (sheafTensor (Pow[p,false,n]) (Tail[d,ps]))) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false (n+1)) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))
        (tensorAssocLineIso ((headLines% actualRRPrimeNegative) C p) (Pow[p,false,n]) (Tail[d,ps]) ((headLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p) ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)) (fun w : InfinitePlace K => ((headNorm% actualRRHorizontalNegativeNorm) C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim p hp (sheafTensor (Pow[p,false,n]) (Tail[d,ps])) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)) (actualRRPrimePowerTailPointCore C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p false n d ps) (actualRRHorizontalPowerTailPacket C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) p hp false d ps n)))
      have k1 := funext fun w : InfinitePlace K =>
        actualRRPowerTailPacket_succ_false C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) (instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedNorm C w.embedding) p hp d ps n
      have hUpper : actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos p hp false d ps (Nat.succ n) =
          (headHaar% originalPointNormHaarChi) C (sheafTensor ((headLines% actualRRPrimeNegative) C p) (sheafTensor (Pow[p,false,n]) (Tail[d,ps]))) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))) (fun w => ((headNorm% actualRRHorizontalNegativeNorm) C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim p hp (sheafTensor (Pow[p,false,n]) (Tail[d,ps])) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)) (actualRRPrimePowerTailPointCore C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p false n d ps) (actualRRHorizontalPowerTailPacket C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) p hp false d ps n)).val) :=
        (congrArg ((headHaar% originalPointNormHaarChi) C (sheafTensor (Pow[p,false,n+1]) (Tail[d,ps])) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false (n+1)) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))) k1).trans hAssoc
      have hIdeal := actualRRArithIsoNorm C (sheafTensor ((headLines% actualRRPrimeNegative) C p) (sheafTensor (Pow[p,false,n]) (Tail[d,ps]))) (twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι (actualRRHorizontalHeadUpperLine C hregular hdim p false d ps n)) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))) (locallyRankOne_twistDown ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι (actualRRHorizontalHeadUpperLine C hregular hdim p false d ps n) ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).cartier (actualRRHorizontalHeadUpperLine_rank C hregular hdim p false d ps n))
        (twistDownIdealTensorIso ((headLines% actualRRHorizontalCartier) C hregular hdim p hp).ι (sheafTensor (Pow[p,false,n]) (Tail[d,ps])) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))) (fun w : InfinitePlace K => actualRRHorizontalHeadLowerPacket
          C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) p hp false d ps n)
      have k3 := funext fun w : InfinitePlace K =>
        actualRRNegativeNorm_ideal C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) (instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedNorm C w.embedding) p hp d ps n
      have hMid : (headHaar% originalPointNormHaarChi) C (sheafTensor ((headLines% actualRRPrimeNegative) C p) (sheafTensor (Pow[p,false,n]) (Tail[d,ps]))) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps))) (fun w => ((headNorm% actualRRHorizontalNegativeNorm) C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim p hp (sheafTensor (Pow[p,false,n]) (Tail[d,ps])) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)) (actualRRPrimePowerTailPointCore C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p false n d ps) (actualRRHorizontalPowerTailPacket C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) p hp false d ps n)).val) =
          (headHaar% originalPointNormHaarChi) C (twistDown E.ι N)
            (locallyRankOne_twistDown E.ι N E.cartier hN) (fun w => (ηA w).val) :=
        (congrArg ((headHaar% originalPointNormHaarChi) C (sheafTensor ((headLines% actualRRPrimeNegative) C p) (sheafTensor (Pow[p,false,n]) (Tail[d,ps]))) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p) (sheafTensor_locallyRankOne _ _ ((headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n) ((headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)))) k3).trans hIdeal
      have hOld : actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos p hp false d ps n =
          (headHaar% originalPointNormHaarChi) C N hN (fun w => (ηB w).val) := rfl
      show actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos p hp false d ps (Nat.succ n) - _ = _
      rw [if_neg Bool.false_ne_true]
      linarith only [hUpper, hMid, hOld]
end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
