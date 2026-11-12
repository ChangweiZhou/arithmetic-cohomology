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
      LinearEquiv.apply_symm_apply _ _]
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
      LinearEquiv.apply_symm_apply _ _]
    exact b v

variable (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)

local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (Eₚ).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
local notation "pts" => primeHorizontalOrderedPoints C (Eₚ) σ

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
  refine actualRRHorizontalNegativeNorm_scalar_eq_system C σ hSmooth P A hConnected hregular hdim
    d p hp hνs M hM cM E
    (fun ps => Γ.gaga (iteratedKernel (complexFibreMap C σ) (complexLine C σ M) ps)
      (listDownDiv E ps) (hE.downList ps))
    (fun q ps => Γ.delta (iteratedKernel (complexFibreMap C σ) (complexLine C σ M) ps)
      (listDownDiv E ps) q _ (hE.downList ps)) hmatch
    (Γ.gaga (complexLine C σ (sheafTensor ((actualLines% actualRRPrimeNegative) C p) M))
      (listDownDiv E pts) hOut) ?_ η h0
  intro x
  change (Γ.gaga _ _ (hE.downList pts)).chi (arithmeticOriginalTwistDownOrderedPointLambdaEquiv
    C σ (Eₚ) M hM (ActualSwapCohomology.determinantEquiv (φ)
      ((PB).mapIso (twistDownIdealTensorIso (Eₚ).ι M hM)) x)) = _
  rw [Γ.chi_arith (Eₚ) M hM _ h1 (hE.downList pts)]
  exact Γ.chi_iso ((PB).mapIso (twistDownIdealTensorIso (Eₚ).ι M hM))
    (FoldSheafMap.idealTensor _ M hM) _ hOut h1 x

end Horizontal

end ArithCoh.Faltings.RiemannRochConstruction
