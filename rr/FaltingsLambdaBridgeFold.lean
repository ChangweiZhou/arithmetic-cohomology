import FaltingsLambdaBridgeGaga

/-! # λ-metric bridge (follow-up 39): the outer recursion of the fold, under GAGA

With the one classical input `FaltingsGagaDeltaFunctor` (rr/FaltingsLambdaBridgeGaga.lean) and the
fibre matching `FaltingsFoldFibreMatching` (below), the GAGA scalar of the FRR metric
`actualRRGreenLambdaNorm … D w` is `exp(−D_w · χ_geom(D)) · ν(D ⊗_w ℂ)` for every Theorem-1 system
`ν` normalised at `O` by the base norm (`actualRRGreenLambdaNorm_gaga_scalar`).

* `chi_arith`: δ-functor naturality ⇒ the arithmetic-to-ordered-kernel transport intertwines the
  comparisons (the `hT` of rr/FaltingsLambdaBridgeAssembly.lean is now derived, not assumed);
* `horizontalNegative_gaga`, `horizontalPositive_gaga`: one horizontal prime, both signs;
* `foldLine_powerNeg/Pos`, `powerNeg_scalar`, `powerPos_scalar`: the power tails;
* `foldLine_tail`, `word_scalar`: induction over the word through the public interface
  `FaltingsLambdaMetric` (`nil`, `insertH`, `insertV`; its `insertH` contains the
  `actualFiniteSignedConsFrom` carrier casts, handled by `scalar_cast`);
* **`actualRRGreenLambdaNorm_gaga_scalar`**: the bridge theorem.

The fibre matching (the fold's Green point core, read in the GAGA fibre coordinate `eQ`, equals the
analytic weight `d.κ`) is a hypothesis, `FaltingsFoldFibreMatching`. It is not implied by
`FaltingsGagaDeltaFunctor`: `FaltingsGagaDeltaFunctor.rescale` multiplies every comparison by one
`c ∈ ℂˣ` and stays a `FaltingsGagaDeltaFunctor`, and `fibreCoordinate_rescale` shows the fibre
element of coordinate `1` is divided by `c` (so its norm changes by `‖c‖⁻¹`). -/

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

namespace ArithCoh.Theta.LambdaLine

/-- The divisors of the negative power tail: `E`, `E − Σ l`, `E − 2Σ l`, … (in the fold's order). -/
def negPowDiv {X : Type*} (E : X →₀ ℤ) (l : List X) : ℕ → (X →₀ ℤ)
  | 0 => E
  | n + 1 => listDownDiv (negPowDiv E l n) l

/-- The divisors of the positive power tail: `E`, `E + Σ l`, `E + 2Σ l`, …. -/
def posPowDiv {X : Type*} (E : X →₀ ℤ) (l : List X) : ℕ → (X →₀ ℤ)
  | 0 => E
  | n + 1 => posPowDiv E l n + pointsDivisor l

theorem listDownDiv_add_pointsDivisor {X : Type*} (E : X →₀ ℤ) (l : List X) :
    listDownDiv (E + pointsDivisor l) l = E := by
  rw [listDownDiv_eq, add_sub_cancel_right]

theorem negPowDiv_eq {X : Type*} (E : X →₀ ℤ) (l : List X) (n : ℕ) :
    negPowDiv E l n = E - (n : ℤ) • pointsDivisor l := by
  induction n with
  | zero => simp [negPowDiv]
  | succ n ih =>
    rw [negPowDiv, listDownDiv_eq, ih, Nat.cast_succ, add_smul, one_smul, sub_sub]

theorem posPowDiv_eq {X : Type*} (E : X →₀ ℤ) (l : List X) (n : ℕ) :
    posPowDiv E l n = E + (n : ℤ) • pointsDivisor l := by
  induction n with
  | zero => simp [posPowDiv]
  | succ n ih =>
    rw [posPowDiv, ih, Nat.cast_succ, add_smul, one_smul, add_assoc]

end ArithCoh.Theta.LambdaLine

namespace ArithCoh.Faltings.RiemannRochConstruction

section Horizontal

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

/-- **Fibre matching at one fold line** (item (4) of the bridge, for the fold's Green core `cN` on
`N` and every suffix): the fold's suffix Green core at `q`, on the fibre element whose GAGA fibre
coordinate (`eQ` of the δ-step) is `1`, equals the analytic weight `d.κ (E − Σ ps) q`. -/
def FoldFibreMatchingAt (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (E : ComplexRationalPoint C σ →₀ ℤ) (h : FoldLine C hregular hdim σ N E) : Prop :=
  ∀ (q : ComplexRationalPoint C σ) (ps : List (ComplexRationalPoint C σ)) (hq : q ∉ ps),
    coreNorm (FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore C σ hSmooth P A
        hConnected N cN ps q hq)
      (pointQuotientDetFibreEquiv C σ q (iteratedKernel (complexFibreMap C σ) N ps)
        (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ps)
        ((topExteriorTransport (Γ.delta (iteratedKernel (complexFibreMap C σ) N ps)
          (listDownDiv E ps) q (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ps)
          (h.downList ps)).eQ).symm (detVector oneBasis))) =
      d.κ (listDownDiv E ps) q

variable {C σ hSmooth P A hConnected hregular hdim}

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
include Γ in
/-- **δ-functor naturality ⇒ the arithmetic-to-ordered-kernel transport is compatible with GAGA.** -/
theorem FaltingsGagaDeltaFunctor.chi_arith (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (N : C.X.Modules) (hN : LocallyRankOne N) (D : ComplexRationalPoint C σ →₀ ℤ)
    (h1 : FoldLine C hregular hdim σ (complexLine C σ (twistDown E.ι N)) D)
    (h3 : FoldLine C hregular hdim σ (iteratedKernel (complexFibreMap C σ) (complexLine C σ N)
      (primeHorizontalOrderedPoints C E σ)) D)
    (x : pointLambda C σ (complexLine C σ (twistDown E.ι N))) :
    (Γ.gaga _ D h3).chi (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E N hN x) =
      (Γ.gaga _ D h1).chi x := by
  have h2 : FoldLine C hregular hdim σ
      (twistDown (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) D :=
    FoldLine.map _ (FoldSheafMap.ordered E _) h3
  have hκ0 := Γ.natural₀ _ (FoldSheafMap.kernel (hregular := hregular) (hdim := hdim) E N) D h1 h2
  have hκ1 := Γ.natural₁ _ (FoldSheafMap.kernel (hregular := hregular) (hdim := hdim) E N) D h1 h2
  have hJ0 := Γ.natural₀ _ (FoldSheafMap.ordered (hregular := hregular) (hdim := hdim) E
    (complexLine C σ N)) D h3 h2
  have hJ1 := Γ.natural₁ _ (FoldSheafMap.ordered (hregular := hregular) (hdim := hdim) E
    (complexLine C σ N)) D h3 h2
  apply InsertionData.GagaAt.chi_transport
  · refine LinearEquiv.ext fun v => ?_
    have a : ∀ y, (Γ.gaga _ D h2).e0 (cohomologyLinearMap (φ)
        (primeHorizontalOrderedKernelIso C E σ (complexLine C σ N)).hom 0 y) =
        (Γ.gaga _ D h3).e0 y := fun y => LinearMap.congr_fun hJ0 y
    have b : ∀ v, (Γ.gaga _ D h2).e0 (cohomologyLinearMap (φ)
        (arithmeticOriginalKernelSheafMap C σ E N) 0 v) = (Γ.gaga _ D h1).e0 v :=
      fun v => LinearMap.congr_fun hκ0 v
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, ← a]
    rw [show cohomologyLinearMap (φ) (primeHorizontalOrderedKernelIso C E σ (complexLine C σ N)).hom 0
        ((ActualSwapCohomology.cohomologyEquiv (φ)
          (primeHorizontalOrderedKernelIso C E σ (complexLine C σ N)) 0).symm
          (cohomologyLinearMap (φ) (arithmeticOriginalKernelSheafMap C σ E N) 0 v)) =
        cohomologyLinearMap (φ) (arithmeticOriginalKernelSheafMap C σ E N) 0 v from
      (ActualSwapCohomology.cohomologyEquiv (φ)
        (primeHorizontalOrderedKernelIso C E σ (complexLine C σ N)) 0).apply_symm_apply _]
    exact b v
  · refine LinearEquiv.ext fun v => ?_
    have a : ∀ y, (Γ.gaga _ D h2).e1 (cohomologyLinearMap (φ)
        (primeHorizontalOrderedKernelIso C E σ (complexLine C σ N)).hom 1 y) =
        (Γ.gaga _ D h3).e1 y := fun y => LinearMap.congr_fun hJ1 y
    have b : ∀ v, (Γ.gaga _ D h2).e1 (cohomologyLinearMap (φ)
        (arithmeticOriginalKernelSheafMap C σ E N) 1 v) = (Γ.gaga _ D h1).e1 v :=
      fun v => LinearMap.congr_fun hκ1 v
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, ← a]
    rw [show cohomologyLinearMap (φ) (primeHorizontalOrderedKernelIso C E σ (complexLine C σ N)).hom 1
        ((ActualSwapCohomology.cohomologyEquiv (φ)
          (primeHorizontalOrderedKernelIso C E σ (complexLine C σ N)) 1).symm
          (cohomologyLinearMap (φ) (arithmeticOriginalKernelSheafMap C σ E N) 1 v)) =
        cohomologyLinearMap (φ) (arithmeticOriginalKernelSheafMap C σ E N) 1 v from
      (ActualSwapCohomology.cohomologyEquiv (φ)
        (primeHorizontalOrderedKernelIso C E σ (complexLine C σ N)) 1).apply_symm_apply _]
    exact b v

variable (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)

local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (Eₚ).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
local notation "pts" => primeHorizontalOrderedPoints C (Eₚ) σ
local notation "Σₚ" => pointsDivisor (X := ComplexRationalPoint C σ) (primeHorizontalOrderedPoints C (Eₚ) σ)

set_option maxHeartbeats 1600000 in
include hSmooth P A hConnected in
/-- **One negative horizontal prime, under the GAGA structure.** -/
theorem horizontalNegative_gaga {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ}
    (hνs : d.IsSystem νs) (M : C.X.Modules) (hM : LocallyRankOne M)
    (cM : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre (complexLine C σ M) q.val))
    (E : ComplexRationalPoint C σ →₀ ℤ) (hE : FoldLine C hregular hdim σ (complexLine C σ M) E)
    (hmatch : FoldFibreMatchingAt C σ hSmooth P A hConnected hregular hdim Γ (complexLine C σ M)
      (pullback_locallyRankOne (complexFibreι C σ) M hM) cM E hE)
    (hOut : FoldLine C hregular hdim σ
      (complexLine C σ (sheafTensor ((actualLines% actualRRPrimeNegative) C p) M))
      (listDownDiv E pts))
    (η : FiniteSignedNormCore.actualRRNormPacket C σ (complexLine C σ M))
    (h0 : (Γ.gaga (complexLine C σ M) E hE).scalar η.val = νs E) :
    (Γ.gaga (complexLine C σ (sheafTensor ((actualLines% actualRRPrimeNegative) C p) M))
      (listDownDiv E pts) hOut).scalar
      (FiniteSignedHorizontalNorm.actualRRHorizontalNegativeNorm C σ hSmooth
      P A hConnected hregular hdim p hp M hM cM η).val = νs (listDownDiv E pts) := by
  have h1 : FoldLine C hregular hdim σ (complexLine C σ (twistDown (Eₚ).ι M)) (listDownDiv E pts) :=
    FoldLine.comap _ (FoldSheafMap.kernel _ M)
      (FoldLine.map _ (FoldSheafMap.ordered _ _) (hE.downList pts))
  have hT : ∀ x, (Γ.gaga (iteratedKernel (complexFibreMap C σ) (complexLine C σ M) pts)
      (listDownDiv E pts) (hE.downList pts)).chi
      (horizontalNegativeTransport C σ hregular hdim p hp M hM x) =
      (Γ.gaga (complexLine C σ (sheafTensor ((actualLines% actualRRPrimeNegative) C p) M))
        (listDownDiv E pts) hOut).chi x := by
    intro x
    change (Γ.gaga _ _ (hE.downList pts)).chi (arithmeticOriginalTwistDownOrderedPointLambdaEquiv
      C σ (Eₚ) M hM (ActualSwapCohomology.determinantEquiv (φ)
        ((PB).mapIso (twistDownIdealTensorIso (Eₚ).ι M hM)) x)) = _
    rw [Γ.chi_arith (Eₚ) M hM _ h1 (hE.downList pts)]
    exact Γ.chi_iso ((PB).mapIso (twistDownIdealTensorIso (Eₚ).ι M hM))
      (FoldSheafMap.idealTensor _ M hM) _ hOut h1 x
  exact actualRRHorizontalNegativeNorm_scalar_eq_system C σ hSmooth P A hConnected hregular hdim
    d p hp hνs M hM cM E
    (fun ps => Γ.gaga (iteratedKernel (complexFibreMap C σ) (complexLine C σ M) ps)
      (listDownDiv E ps) (hE.downList ps))
    (fun q ps => Γ.delta (iteratedKernel (complexFibreMap C σ) (complexLine C σ M) ps)
      (listDownDiv E ps) q _ (hE.downList ps)) hmatch
    (Γ.gaga (complexLine C σ (sheafTensor ((actualLines% actualRRPrimeNegative) C p) M))
      (listDownDiv E pts) hOut) hT η h0

local notation "Iₚ" => (actualLines% actualRRPrimeNegative) C p
local notation "Qₚ" => (actualLines% actualRRPrimePositive) C hregular hdim p

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- The fold line of the negative horizontal step: `I_p ⊗ M` has divisor `E − Σ_{x ∈ E_p(ℂ)} x`. -/
theorem foldLine_negativeStep (M : C.X.Modules) (hM : LocallyRankOne M)
    {E : ComplexRationalPoint C σ →₀ ℤ} (hE : FoldLine C hregular hdim σ (complexLine C σ M) E) :
    FoldLine C hregular hdim σ (complexLine C σ (sheafTensor (Iₚ) M)) (listDownDiv E pts) :=
  FoldLine.comap _ (FoldSheafMap.idealTensor (Eₚ) M hM)
    (FoldLine.comap _ (FoldSheafMap.kernel _ M)
      (FoldLine.map _ (FoldSheafMap.ordered _ _) (hE.downList pts)))

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- The fold line of the positive horizontal step: `P_p ⊗ M` has divisor `E + Σ_{x ∈ E_p(ℂ)} x`. -/
theorem foldLine_positiveStep (M : C.X.Modules) (hM : LocallyRankOne M)
    {E : ComplexRationalPoint C σ →₀ ℤ} (hE : FoldLine C hregular hdim σ (complexLine C σ M) E) :
    FoldLine C hregular hdim σ (complexLine C σ (sheafTensor (Qₚ) M)) (E + Σₚ) :=
  FoldLine.upList pts
    ((FoldLine.comap _ (FoldSheafMap.ordered (Eₚ) _)
      (FoldLine.map _ (FoldSheafMap.kernel (Eₚ) _)
        (FoldLine.comap _ (FoldSheafMap.cancel p M hM) hE))).congr
      (listDownDiv_add_pointsDivisor E pts).symm)

set_option maxHeartbeats 1600000 in
include hSmooth P A hConnected in
/-- **One positive horizontal prime, under the GAGA structure.** -/
theorem horizontalPositive_gaga {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ}
    (hνs : d.IsSystem νs) (M : C.X.Modules) (hM : LocallyRankOne M)
    (cB : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre
        (complexLine C σ (sheafTensor (Qₚ) M)) q.val))
    (E : ComplexRationalPoint C σ →₀ ℤ) (hE : FoldLine C hregular hdim σ (complexLine C σ M) E)
    (hQM : FoldLine C hregular hdim σ (complexLine C σ (sheafTensor (Qₚ) M))
      (E + Σₚ))
    (hmatch : FoldFibreMatchingAt C σ hSmooth P A hConnected hregular hdim Γ
      (complexLine C σ (sheafTensor (Qₚ) M))
      (pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ M
        ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM))
      cB (E + Σₚ) hQM)
    (η : FiniteSignedNormCore.actualRRNormPacket C σ (complexLine C σ M))
    (h0 : (Γ.gaga (complexLine C σ M) E hE).scalar η.val = νs E) :
    (Γ.gaga (complexLine C σ (sheafTensor (Qₚ) M)) (E + Σₚ) hQM).scalar
      (FiniteSignedHorizontalNorm.actualRRHorizontalPositiveNorm C σ hSmooth
        P A hConnected hregular hdim p hp M hM cB η).val = νs (E + Σₚ) := by
  have hEq := listDownDiv_add_pointsDivisor E pts
  have hIn : FoldLine C hregular hdim σ (complexLine C σ M) (listDownDiv (E + Σₚ) pts) :=
    hE.congr hEq.symm
  have h0' : (Γ.gaga (complexLine C σ M) _ hIn).scalar η.val =
      νs (listDownDiv (E + Σₚ) pts) := by
    rw [Γ.scalar_congr hIn hE hEq η.val, h0, hEq]
  have h1 : FoldLine C hregular hdim σ
      (complexLine C σ (twistDown (Eₚ).ι (sheafTensor (Qₚ) M)))
      (listDownDiv (E + Σₚ) pts) :=
    FoldLine.comap _ (FoldSheafMap.kernel _ _)
      (FoldLine.map _ (FoldSheafMap.ordered _ _) (hQM.downList pts))
  have hT : ∀ x, (Γ.gaga (complexLine C σ M) _ hIn).chi
      (horizontalPositiveTransport C σ hregular hdim p hp M hM x) =
      (Γ.gaga (iteratedKernel (complexFibreMap C σ) (complexLine C σ (sheafTensor (Qₚ) M)) pts)
        (listDownDiv (E + Σₚ) pts) (hQM.downList pts)).chi x := by
    intro x
    change (Γ.gaga (complexLine C σ M) _ hIn).chi (ActualSwapCohomology.determinantEquiv (φ)
      ((PB).mapIso ((actualCancel% actualRRPositiveCancellation) C hregular hdim p M hM))
      ((arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ (Eₚ) (sheafTensor (Qₚ) M)
        (sheafTensor_locallyRankOne _ M
          ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM)).symm x)) = _
    refine (Γ.chi_iso ((PB).mapIso ((actualCancel% actualRRPositiveCancellation) C hregular hdim
      p M hM)) (FoldSheafMap.cancel p M hM) _ h1 hIn _).trans ?_
    have key := Γ.chi_arith (Eₚ) _ (sheafTensor_locallyRankOne _ M
      ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM) _ h1
      (hQM.downList pts) ((arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ (Eₚ)
        (sheafTensor (Qₚ) M) (sheafTensor_locallyRankOne _ M
          ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM)).symm x)
    rw [LinearEquiv.apply_symm_apply] at key
    exact key.symm
  exact actualRRHorizontalPositiveNorm_scalar_eq_system C σ hSmooth P A hConnected hregular hdim
    d p hp hνs M hM cB (E + Σₚ)
    (fun ps => Γ.gaga (iteratedKernel (complexFibreMap C σ) (complexLine C σ (sheafTensor (Qₚ) M)) ps)
      (listDownDiv (E + Σₚ) ps) (hQM.downList ps))
    (fun q ps => Γ.delta (iteratedKernel (complexFibreMap C σ)
      (complexLine C σ (sheafTensor (Qₚ) M)) ps)
      (listDownDiv (E + Σₚ) ps) q _ (hQM.downList ps)) hmatch
    (Γ.gaga (complexLine C σ M) _ hIn) hT η h0'

local notation "Tail[" d "," ps "]" => (actualLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "Pow[" s "," n "]" => (actualLines% actualRRPrimePower) C hregular hdim p s n

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- The fold lines of the negative power tail. -/
theorem foldLine_powerNeg (a : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C)) {E : ComplexRationalPoint C σ →₀ ℤ}
    (hE : FoldLine C hregular hdim σ (complexLine C σ (Tail[a,ps])) E) :
    ∀ n : ℕ, FoldLine C hregular hdim σ (complexLine C σ (sheafTensor (Pow[false,n]) (Tail[a,ps])))
      (negPowDiv E pts n)
  | 0 => FoldLine.comap _ (FoldSheafMap.unitor _) hE
  | n + 1 => FoldLine.comap _ (FoldSheafMap.assoc _ _ _
      ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
      ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
      ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))
      (foldLine_negativeStep p hp _ (sheafTensor_locallyRankOne _ _
        ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
        ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))
        (foldLine_powerNeg a ps hE n))

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- The fold lines of the positive power tail. -/
theorem foldLine_powerPos (a : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C)) {E : ComplexRationalPoint C σ →₀ ℤ}
    (hE : FoldLine C hregular hdim σ (complexLine C σ (Tail[a,ps])) E) :
    ∀ n : ℕ, FoldLine C hregular hdim σ (complexLine C σ (sheafTensor (Pow[true,n]) (Tail[a,ps])))
      (posPowDiv E pts n)
  | 0 => FoldLine.comap _ (FoldSheafMap.unitor _) hE
  | n + 1 => FoldLine.comap _ (FoldSheafMap.assoc _ _ _
      ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
      ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
      ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))
      (foldLine_positiveStep p hp _ (sheafTensor_locallyRankOne _ _
        ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
        ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))
        (foldLine_powerPos a ps hE n))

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
    have hR := (actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n
    have hTail := (actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps
    have hM := sheafTensor_locallyRankOne _ _ hR hTail
    have hOut := foldLine_negativeStep p hp _ hM (foldLine_powerNeg p hp a ps hE n)
    have hstep := horizontalNegative_gaga Γ p hp hνs _ hM
      (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n a ps)
      _ (foldLine_powerNeg p hp a ps hE n) (hmatch n _) hOut (T n) ih
    have hiso := Γ.scalar_iso ((PB).mapIso (X := sheafTensor (Pow[false,n+1]) (Tail[a,ps]))
      (tensorAssocLineIso (Iₚ) (Pow[false,n]) (Tail[a,ps])
        ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p) hR hTail))
      (FoldSheafMap.assoc (Iₚ) (Pow[false,n]) (Tail[a,ps])
        ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p) hR hTail)
      (listDownDiv (negPowDiv E pts n) pts) (foldLine_powerNeg p hp a ps hE (n + 1)) hOut
      (FiniteSignedHorizontalNorm.actualRRHorizontalNegativeNorm C σ hSmooth P A hConnected
        hregular hdim p hp (sheafTensor (Pow[false,n]) (Tail[a,ps])) hM
        (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n a ps)
        (T n)).val
    rw [hTs n]
    exact hiso.trans hstep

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
    have hR := (actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n
    have hTail := (actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps
    have hM := sheafTensor_locallyRankOne _ _ hR hTail
    have hQM := foldLine_positiveStep p hp _ hM (foldLine_powerPos p hp a ps hE n)
    have hstep := horizontalPositive_gaga Γ p hp hνs _ hM (cB n)
      _ (foldLine_powerPos p hp a ps hE n) hQM (hmatch n _) (T n) ih
    have hiso := Γ.scalar_iso ((PB).mapIso (X := sheafTensor (Pow[true,n+1]) (Tail[a,ps]))
      (tensorAssocLineIso (Qₚ) (Pow[true,n]) (Tail[a,ps])
        ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hR hTail))
      (FoldSheafMap.assoc (Qₚ) (Pow[true,n]) (Tail[a,ps])
        ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hR hTail)
      (posPowDiv E pts n + Σₚ) (foldLine_powerPos p hp a ps hE (n + 1)) hQM
      (FiniteSignedHorizontalNorm.actualRRHorizontalPositiveNorm C σ hSmooth P A hConnected
        hregular hdim p hp (sheafTensor (Pow[true,n]) (Tail[a,ps])) hM (cB n) (T n)).val
    rw [hTs n]
    exact hiso.trans hstep

end Horizontal

end ArithCoh.Faltings.RiemannRochConstruction
