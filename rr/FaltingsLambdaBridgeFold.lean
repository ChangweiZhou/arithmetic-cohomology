import FaltingsLambdaBridgeHorizontal

/-! # λ-metric bridge (follow-up 39): the power tails under the GAGA structure

Part 2 of the outer recursion. **`powerNeg_scalar`**, **`powerPos_scalar`**: for any family `T n` of
norms on `λ(O(∓n·p) ⊗ T)` satisfying the fold's recursion equations (`hT0`: unitor pull-back;
`hTs`: associator pull-back of one horizontal step with the fold's Green core), the GAGA scalar of
`T n` is `ν (E ∓ n · Σ_{x ∈ p(ℂ)} x)` whenever the base has scalar `ν E`. The recursion equations are
discharged for the actual fold in rr/FaltingsLambdaBridgeWord.lean by the existing readbacks
`actualRRPowerTailPacket_succ_{true,false}` (rr/FaltingsRRActualHorizontalPowerHeadTransport.lean).

Engineering: the `HasExt` instances are the fold module's own instance constants (attribute
`local instance`), and no proof term is `have`-bound inside compared terms; with fresh local
instances (whose types elaborate a different `Abelian` instance path) the kernel/elaborator
comparisons with the fold's determinant lines exhaust memory. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.TwistGeneration
open ArithCoh.FiniteHermitian ArithCoh.Theta.LambdaLine ArithCoh.Theta.LambdaLine.FoldBridge
open scoped TensorProduct

local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "orderedIso%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))



namespace ArithCoh.Faltings.RiemannRochConstruction

section PowerTails

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
/- The instance constants of the fold's own module (rr/FaltingsRRActualFiniteSignedHorizontalNorm.lean),
so that the determinant lines here and in the fold carry syntactically the same `HasExt` proofs. -/
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φ" => baseHom (complexFibreMap C σ)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
variable [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  {d : InsertionData (ComplexRationalPoint C σ) AL AΩ}
  (Γ : FaltingsGagaDeltaFunctor C hregular hdim σ d)

variable {C σ hSmooth P A hConnected hregular hdim}
variable (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)

local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (Eₚ).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
local notation "pts" => primeHorizontalOrderedPoints C (Eₚ) σ
local notation "Σₚ" => pointsDivisor (X := ComplexRationalPoint C σ) (primeHorizontalOrderedPoints C (Eₚ) σ)
local notation "Iₚ" => (actualLines% actualRRPrimeNegative) C p
local notation "Qₚ" => (actualLines% actualRRPrimePositive) C hregular hdim p
local notation "Tail[" d "," ps "]" => (actualLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "Pow[" s "," n "]" => (actualLines% actualRRPrimePower) C hregular hdim p s n
local notation "hPow[" s "," n "]" => (actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p s n
local notation "hTail[" a "," ps "]" =>
  (actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps
local notation "hIₚ" => (actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "hQₚ" => (actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p

set_option maxHeartbeats 800000 in
include hSmooth P A hConnected in
/-- **The negative power tail, under GAGA**, for any family `T` satisfying the fold's recursion
equations (`hT0`: unitor pull-back of `η`; `hTs`: associator pull-back of the negative horizontal
step with the fold's Green core `actualRRPrimePowerTailPointCore`). -/
theorem powerNeg_scalar {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ} (hνs : d.IsSystem νs)
    (a : (actualLines% actualRRPrime) C →₀ ℤ) (ps : List ((actualLines% actualRRPrime) C))
    {E : ComplexRationalPoint C σ →₀ ℤ}
    (hE : FoldLine C hregular hdim σ (complexLine C σ (Tail[a,ps])) E)
    (hmatch : ∀ (n : ℕ) (h : FoldLine C hregular hdim σ
        (complexLine C σ (sheafTensor (Pow[false,n]) (Tail[a,ps]))) (negPowDiv E pts n)),
      FoldFibreMatchingAt C σ hSmooth P A hConnected hregular hdim Γ
        (complexLine C σ (sheafTensor (Pow[false,n]) (Tail[a,ps])))
        (pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ _
          ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
          ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps)))
        (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n a ps)
        (negPowDiv E pts n) h)
    (η : FiniteSignedNormCore.actualRRNormPacket C σ (complexLine C σ (Tail[a,ps])))
    (hη : (Γ.gaga _ E hE).scalar η.val = νs E)
    (T : ∀ n : ℕ, FiniteSignedNormCore.actualRRNormPacket C σ
      (complexLine C σ (sheafTensor (Pow[false,n]) (Tail[a,ps]))))
    (hT0 : (T 0).val = fun x => η.val (ActualSwapCohomology.determinantEquiv (φ)
      ((PB).mapIso (X := sheafTensor (Pow[false,0]) (Tail[a,ps]))
        (sheafTensorLeftUnitIso (Tail[a,ps]))) x))
    (hTs : ∀ n : ℕ, (T (n + 1)).val = fun x =>
      (FiniteSignedHorizontalNorm.actualRRHorizontalNegativeNorm C σ hSmooth P A hConnected
        hregular hdim p hp (sheafTensor (Pow[false,n]) (Tail[a,ps]))
        (sheafTensor_locallyRankOne _ _
          ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
          ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))
        (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n a ps)
        (T n)).val
      (ActualSwapCohomology.determinantEquiv (φ)
        ((PB).mapIso (X := sheafTensor (Pow[false,n+1]) (Tail[a,ps]))
          (tensorAssocLineIso (Iₚ) (Pow[false,n]) (Tail[a,ps])
            ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
            ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
            ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))) x)) :
    ∀ n : ℕ, (Γ.gaga (complexLine C σ (sheafTensor (Pow[false,n]) (Tail[a,ps])))
      (negPowDiv E pts n) (foldLine_powerNeg p hp a ps hE n)).scalar (T n).val =
        νs (negPowDiv E pts n)
  := by
  intro n
  induction n with
  | zero =>
    rw [hT0]
    exact (Γ.scalar_iso _ (FoldSheafMap.unitor _) E _ hE η.val).trans hη
  | succ n ih =>
    rw [hTs n]
    exact (Γ.scalar_iso (N := complexLine C σ (sheafTensor (Pow[false,n+1]) (Tail[a,ps])))
      (N' := complexLine C σ (sheafTensor (Iₚ) (sheafTensor (Pow[false,n]) (Tail[a,ps]))))
      ((PB).mapIso (X := sheafTensor (Pow[false,n+1]) (Tail[a,ps]))
        (tensorAssocLineIso (Iₚ) (Pow[false,n]) (Tail[a,ps]) (hIₚ) (hPow[false,n]) (hTail[a,ps])))
      (FoldSheafMap.assoc (Iₚ) (Pow[false,n]) (Tail[a,ps]) (hIₚ) (hPow[false,n]) (hTail[a,ps]))
      (negPowDiv E pts (n + 1)) (foldLine_powerNeg p hp a ps hE (n + 1))
      ((foldLine_negativeStep p hp _ (sheafTensor_locallyRankOne _ _ (hPow[false,n]) (hTail[a,ps]))
        (foldLine_powerNeg p hp a ps hE n)).congr (negPowDiv_succ E pts n).symm)
      (FiniteSignedHorizontalNorm.actualRRHorizontalNegativeNorm C σ hSmooth P A hConnected
        hregular hdim p hp (sheafTensor (Pow[false,n]) (Tail[a,ps]))
        (sheafTensor_locallyRankOne _ _ (hPow[false,n]) (hTail[a,ps]))
        (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n a ps)
        (T n)).val).trans
      ((Γ.scalar_congr _ (foldLine_negativeStep p hp _
        (sheafTensor_locallyRankOne _ _ (hPow[false,n]) (hTail[a,ps]))
        (foldLine_powerNeg p hp a ps hE n)) (negPowDiv_succ E pts n) _).trans
      (horizontalNegative_gaga Γ p hp hνs _ (sheafTensor_locallyRankOne _ _ (hPow[false,n]) (hTail[a,ps]))
        (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n a ps)
        _ (foldLine_powerNeg p hp a ps hE n) (hmatch n _)
        (foldLine_negativeStep p hp _ (sheafTensor_locallyRankOne _ _ (hPow[false,n]) (hTail[a,ps]))
          (foldLine_powerNeg p hp a ps hE n)) (T n) ih))

set_option maxHeartbeats 800000 in
include hSmooth P A hConnected in
/-- **The positive power tail, under GAGA**, for any family `T` satisfying the fold's recursion
equations, with the fold's Green cores `cB n` on `P_p ⊗ (P_p^{⊗n} ⊗ T)`. -/
theorem powerPos_scalar {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ} (hνs : d.IsSystem νs)
    (a : (actualLines% actualRRPrime) C →₀ ℤ) (ps : List ((actualLines% actualRRPrime) C))
    {E : ComplexRationalPoint C σ →₀ ℤ}
    (hE : FoldLine C hregular hdim σ (complexLine C σ (Tail[a,ps])) E)
    (cB : ∀ (n : ℕ) (q : ComplexRationalPoint C σ), InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre
        (complexLine C σ (sheafTensor (Qₚ) (sheafTensor (Pow[true,n]) (Tail[a,ps])))) q.val))
    (hmatch : ∀ (n : ℕ) (h : FoldLine C hregular hdim σ
        (complexLine C σ (sheafTensor (Qₚ) (sheafTensor (Pow[true,n]) (Tail[a,ps]))))
        (posPowDiv E pts n + Σₚ)),
      FoldFibreMatchingAt C σ hSmooth P A hConnected hregular hdim Γ
        (complexLine C σ (sheafTensor (Qₚ) (sheafTensor (Pow[true,n]) (Tail[a,ps]))))
        (pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ _
          ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
          (sheafTensor_locallyRankOne _ _
            ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
            ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))))
        (cB n) (posPowDiv E pts n + Σₚ) h)
    (η : FiniteSignedNormCore.actualRRNormPacket C σ (complexLine C σ (Tail[a,ps])))
    (hη : (Γ.gaga _ E hE).scalar η.val = νs E)
    (T : ∀ n : ℕ, FiniteSignedNormCore.actualRRNormPacket C σ
      (complexLine C σ (sheafTensor (Pow[true,n]) (Tail[a,ps]))))
    (hT0 : (T 0).val = fun x => η.val (ActualSwapCohomology.determinantEquiv (φ)
      ((PB).mapIso (X := sheafTensor (Pow[true,0]) (Tail[a,ps]))
        (sheafTensorLeftUnitIso (Tail[a,ps]))) x))
    (hTs : ∀ n : ℕ, (T (n + 1)).val = fun x =>
      (FiniteSignedHorizontalNorm.actualRRHorizontalPositiveNorm C σ hSmooth P A hConnected
        hregular hdim p hp (sheafTensor (Pow[true,n]) (Tail[a,ps]))
        (sheafTensor_locallyRankOne _ _
          ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
          ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))
        (cB n) (T n)).val
      (ActualSwapCohomology.determinantEquiv (φ)
        ((PB).mapIso (X := sheafTensor (Pow[true,n+1]) (Tail[a,ps]))
          (tensorAssocLineIso (Qₚ) (Pow[true,n]) (Tail[a,ps])
            ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
            ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
            ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))) x)) :
    ∀ n : ℕ, (Γ.gaga (complexLine C σ (sheafTensor (Pow[true,n]) (Tail[a,ps])))
      (posPowDiv E pts n) (foldLine_powerPos p hp a ps hE n)).scalar (T n).val =
        νs (posPowDiv E pts n)
  := by
  intro n
  induction n with
  | zero =>
    rw [hT0]
    exact (Γ.scalar_iso _ (FoldSheafMap.unitor _) E _ hE η.val).trans hη
  | succ n ih =>
    rw [hTs n]
    exact (Γ.scalar_iso (N := complexLine C σ (sheafTensor (Pow[true,n+1]) (Tail[a,ps])))
      (N' := complexLine C σ (sheafTensor (Qₚ) (sheafTensor (Pow[true,n]) (Tail[a,ps]))))
      ((PB).mapIso (X := sheafTensor (Pow[true,n+1]) (Tail[a,ps]))
        (tensorAssocLineIso (Qₚ) (Pow[true,n]) (Tail[a,ps]) (hQₚ) (hPow[true,n]) (hTail[a,ps])))
      (FoldSheafMap.assoc (Qₚ) (Pow[true,n]) (Tail[a,ps]) (hQₚ) (hPow[true,n]) (hTail[a,ps]))
      (posPowDiv E pts (n + 1)) (foldLine_powerPos p hp a ps hE (n + 1))
      (foldLine_positiveStep p hp _ (sheafTensor_locallyRankOne _ _ (hPow[true,n]) (hTail[a,ps]))
        (foldLine_powerPos p hp a ps hE n))
      (FiniteSignedHorizontalNorm.actualRRHorizontalPositiveNorm C σ hSmooth P A hConnected
        hregular hdim p hp (sheafTensor (Pow[true,n]) (Tail[a,ps]))
        (sheafTensor_locallyRankOne _ _ (hPow[true,n]) (hTail[a,ps])) (cB n) (T n)).val).trans
      (horizontalPositive_gaga Γ p hp hνs _ (sheafTensor_locallyRankOne _ _ (hPow[true,n]) (hTail[a,ps]))
        (cB n) _ (foldLine_powerPos p hp a ps hE n)
        (foldLine_positiveStep p hp _ (sheafTensor_locallyRankOne _ _ (hPow[true,n]) (hTail[a,ps]))
          (foldLine_powerPos p hp a ps hE n)) (hmatch n _) (T n) ih)

end PowerTails

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.powerNeg_scalar
#print axioms ArithCoh.Faltings.RiemannRochConstruction.powerPos_scalar
