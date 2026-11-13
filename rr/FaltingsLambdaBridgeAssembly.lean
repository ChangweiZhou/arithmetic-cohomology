import FaltingsLambdaBridgeDown
import FaltingsRRActualNumericalInfinity
import FaltingsRRActualFiniteSignedHorizontalNorm

/-! # λ-metric bridge: transports, the archimedean factor (4), one horizontal prime (3)

* `GagaAt.scalar_of_chi`: a norm pulled back along any linear equivalence `T` of determinant lines
  has the same GAGA scalar when `T` intertwines the two GAGA comparisons (`χ' ∘ T = χ`). This covers
  every transport of the fold (`actualRRPullNorm` along `determinantEquiv`, along
  `arithmeticOriginalTwistDownOrderedPointLambdaEquiv`, and their composites); `GagaAt.scalar_transport`
  (rr/FaltingsLambdaBridgeStep.lean) is the special case of exterior transports.
* **`actualRRGreenLambdaNorm_scalar`** (step (4)): for every GAGA comparison at the fold's line
  `O(D) ⊗_w ℂ`, the GAGA scalar of the FRR norm `actualRRGreenLambdaNorm … D w` is
  `exp(−D.2 w · χ_geom(D))` times the scalar of the finite fold `actualRRFiniteSignedNorm … D.1`
  (`rfl`; `GagaAt.scalar` is homogeneous by definition).
* **`actualRRHorizontalNegativeNorm_scalar_eq_system`**, **`actualRRHorizontalPositiveNorm_scalar_eq_system`**
  (step (3) for one horizontal prime, both signs, on the fold's actual definitions
  `FiniteSignedHorizontalNorm.actualRRHorizontal{Negative,Positive}Norm`): the GAGA scalar moves from
  `ν D` to `ν (D − Σ_{x ∈ E_p(ℂ)} x)` (resp. back), for every Theorem-1 system `ν`. Hypotheses: the
  ordered GAGA family, its point-step data `S` and fibre matching `h4` (items 1–4, see
  rr/FaltingsLambdaBridgeDown.lean), one more GAGA comparison at the other end, and GAGA naturality
  `hT` for the fold's transport (`horizontalNegativeTransport`, `horizontalPositiveTransport`).

Not done: the outer recursion `actualRRFiniteSignedNormList` (power tails `n` times, associators,
unit isos and vertical pullbacks via `GagaAt.scalar_determinantEquiv`/`scalar_of_chi`, the
`actualFiniteSignedConsFrom` casts), hence no single theorem `scalar(actualRRGreenLambdaNorm … D w)
= exp(…) · ν(D ⊗_w ℂ)` yet.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Theta.LambdaLine ArithCoh.Theta.LambdaLine.FoldBridge
open scoped TensorProduct

namespace ArithCoh.Theta.LambdaLine.InsertionData

variable {X : Type*} {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
  [Module ℂ AΩ] {d : ArithCoh.Theta.LambdaLine.InsertionData X AL AΩ}
  {E : X →₀ ℤ} {H0 H1 H0' H1' : Type*} [AddCommGroup H0] [Module ℂ H0]
  [AddCommGroup H1] [Module ℂ H1] [AddCommGroup H0'] [Module ℂ H0']
  [AddCommGroup H1'] [Module ℂ H1']

/-- **Transport along an intertwining map (step 2, general form).** -/
theorem GagaAt.scalar_of_chi (c : d.GagaAt E H0 H1) (c' : d.GagaAt E H0' H1')
    (T : CohomologyLine H0 H1 ≃ₗ[ℂ] CohomologyLine H0' H1')
    (hT : ∀ x, c'.chi (T x) = c.chi x) (η : CohomologyLine H0' H1' → ℝ) :
    c.scalar (fun x => η (T x)) = c'.scalar η := by
  unfold GagaAt.scalar
  show η (T (c.chi.symm (d.refGen E))) = η (c'.chi.symm (d.refGen E))
  congr 1
  apply c'.chi.injective
  rw [hT, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end ArithCoh.Theta.LambdaLine.InsertionData

local macro "wholeInfinityLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]

/-- **Step (4): the archimedean factor.** Read through any GAGA comparison at the fold's line, the
FRR metric of `O(D)` at `w` is `exp(−D_w · χ_geom(D))` times the finite fold. -/
theorem actualRRGreenLambdaNorm_scalar (D : (wholeInfinityLines% actualRRDivisor) C)
    (w : InfinitePlace K)
    (d : InsertionData (ComplexRationalPoint C w.embedding) AL AΩ)
    (c : d.GagaAt (actualRRDivisorAtPlace C hregular hdim w.embedding D)
      (pointH C w.embedding (complexLine C w.embedding
        ((wholeInfinityLines% actualRRDivisorSheaf) C hregular hdim D)) 0)
      (pointH C w.embedding (complexLine C w.embedding
        ((wholeInfinityLines% actualRRDivisorSheaf) C hregular hdim D)) 1)) :
    c.scalar (actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        D w) =
      Real.exp (-D.2 w * actualRRGeometricEuler C hregular hdim D) *
        c.scalar (actualRRFiniteSignedNorm (C := C) (σ := w.embedding) (hSmooth := hSmooth)
          (P := P w) (A := A w) (hConnected := hConnected w)
          (hregular := hregular) (hdim := hdim)
          (ν0 := ν0 w) (hν0Hom := hν0Hom w) (hν0Pos := hν0Pos w) D.1) :=
  rfl

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Theta.LambdaLine.InsertionData.GagaAt.scalar_of_chi
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenLambdaNorm_scalar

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

open CategoryTheory.Limits TopologicalSpace ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.Archimedean.OrderedFamily ArithCoh.FiniteHermitian

section HorizontalNegative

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
  (d : InsertionData (ComplexRationalPoint C σ) AL AΩ)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)

local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (Eₚ).D := (actualLines% actualRRPrimeClosure_isIntegral) C p

/-- The determinant-line transport of the fold's negative horizontal step
(`J : I_p ⊗ M ≅ M(−E_p)` on the complex fibre, then the arithmetic-to-ordered-kernel identification). -/
abbrev horizontalNegativeTransport (M : C.X.Modules) (hM : LocallyRankOne M) :=
  (ActualSwapCohomology.determinantEquiv (baseHom (complexFibreMap C σ))
    ((Scheme.Modules.pullback (complexFibreι C σ)).mapIso
      (twistDownIdealTensorIso (Eₚ).ι M hM))).trans
    (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ (Eₚ) M hM)

include hSmooth in
/-- **Step (3) for one negative horizontal prime of the fold.** The fold's
`actualRRHorizontalNegativeNorm` (transport `I_p ⊗ M ≅ M(−E_p) ≅ M(−Σ_{x ∈ E_p(ℂ)} x)`, then the
ordered downward insertion with the suffix Green cores) has GAGA scalar `ν (D − Σ x)` on
`λ(I_p ⊗ M)` whenever its input on `λ(M)` has scalar `ν D`. Inputs: the ordered GAGA family `G`
along the kernel of `M ⊗ ℂ` with step data `S` and fibre matching `h4` (as in
`actualRROrderedDownNorm_scalar_eq_system`), a GAGA comparison `cOut` for `I_p ⊗ M`, and the
naturality `hT` of GAGA for the transport. -/
theorem actualRRHorizontalNegativeNorm_scalar_eq_system
    {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ} (hνs : d.IsSystem νs)
    (M : C.X.Modules) (hM : LocallyRankOne M)
    (cM : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre (complexLine C σ M) q.val))
    (D : ComplexRationalPoint C σ →₀ ℤ)
    (G : OrderedGaga C σ d (complexLine C σ M) D)
    (S : ∀ (q : ComplexRationalPoint C σ) (ps : List (ComplexRationalPoint C σ)),
      InsertionData.PointGagaStep (listDownDiv D ps) q
        (iteratedKernel (complexFibreMap C σ) (complexLine C σ M) ps)
        (iteratedKernel_locallyRankOne (complexFibreMap C σ) (complexLine C σ M)
          (pullback_locallyRankOne (complexFibreι C σ) M hM) ps) (G ps) (G (q :: ps)))
    (h4 : ∀ (q : ComplexRationalPoint C σ) (ps : List (ComplexRationalPoint C σ)) (hq : q ∉ ps),
      coreNorm (FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore C σ hSmooth P A
          hConnected (complexLine C σ M) cM ps q hq)
        (pointQuotientDetFibreEquiv C σ q
          (iteratedKernel (complexFibreMap C σ) (complexLine C σ M) ps)
          (iteratedKernel_locallyRankOne (complexFibreMap C σ) (complexLine C σ M)
            (pullback_locallyRankOne (complexFibreι C σ) M hM) ps)
          ((topExteriorTransport (S q ps).eQ).symm (detVector oneBasis))) =
        d.κ (listDownDiv D ps) q)
    (cOut : d.GagaAt (listDownDiv D (primeHorizontalOrderedPoints C (Eₚ) σ))
      (pointH C σ (complexLine C σ (sheafTensor ((actualLines% actualRRPrimeNegative) C p) M)) 0)
      (pointH C σ (complexLine C σ (sheafTensor ((actualLines% actualRRPrimeNegative) C p) M)) 1))
    (hT : ∀ x, (G (primeHorizontalOrderedPoints C (Eₚ) σ)).chi
      (horizontalNegativeTransport C σ hregular hdim p hp M hM x) = cOut.chi x)
    (η : FiniteSignedNormCore.actualRRNormPacket C σ (complexLine C σ M))
    (h0 : (G []).scalar η.val = νs D) :
    cOut.scalar (FiniteSignedHorizontalNorm.actualRRHorizontalNegativeNorm C σ hSmooth P A
        hConnected hregular hdim p hp M hM cM η).val =
      νs (listDownDiv D (primeHorizontalOrderedPoints C (Eₚ) σ)) := by
  have hdown := actualRROrderedDownNorm_scalar_eq_system C σ hSmooth P A hConnected d
    (complexLine C σ M) (pullback_locallyRankOne (complexFibreι C σ) M hM) cM D hνs G S h4 η h0
    (primeHorizontalOrderedPoints C (Eₚ) σ)
    ((orderedIso% primeHorizontalOrderedPoints_nodup) C (Eₚ) σ)
  rw [← hdown]
  exact InsertionData.GagaAt.scalar_of_chi cOut _ _ hT _

/-- The determinant-line transport of the fold's positive horizontal step
(ordered kernel of `P_p ⊗ M` `≅ (P_p ⊗ M)(−E_p)` `≅ M`, the positive cancellation). -/
abbrev horizontalPositiveTransport (M : C.X.Modules) (hM : LocallyRankOne M) :=
  (arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ (Eₚ)
    (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) M)
    (sheafTensor_locallyRankOne _ M
      ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM)).symm.trans
    (ActualSwapCohomology.determinantEquiv (baseHom (complexFibreMap C σ))
      ((Scheme.Modules.pullback (complexFibreι C σ)).mapIso
        ((actualCancel% actualRRPositiveCancellation) C hregular hdim p M hM)))

set_option maxHeartbeats 4000000 in
include hSmooth in
/-- **Step (3) for one positive horizontal prime of the fold.** The fold's
`actualRRHorizontalPositiveNorm` (pull through `ordered kernel of P_p ⊗ M ≅ M`, then the ordered
upward insertion of the points of `E_p` with the suffix Green cores) has GAGA scalar `ν D` on
`λ(P_p ⊗ M)` whenever its input on `λ(M)` has scalar `ν (D − Σ_{x ∈ E_p(ℂ)} x)`. Inputs: the
ordered GAGA family `G` along the kernel of `(P_p ⊗ M) ⊗ ℂ` with step data `S` and fibre matching
`h4`, a GAGA comparison `cIn` for `M`, and the naturality `hT` of GAGA for the transport. -/
theorem actualRRHorizontalPositiveNorm_scalar_eq_system
    {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ} (hνs : d.IsSystem νs)
    (M : C.X.Modules) (hM : LocallyRankOne M)
    (cB : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre (complexLine C σ
        (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) M)) q.val))
    (D : ComplexRationalPoint C σ →₀ ℤ)
    (G : OrderedGaga C σ d
      (complexLine C σ (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) M)) D)
    (S : ∀ (q : ComplexRationalPoint C σ) (ps : List (ComplexRationalPoint C σ)),
      InsertionData.PointGagaStep (listDownDiv D ps) q
        (iteratedKernel (complexFibreMap C σ) (complexLine C σ
          (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) M)) ps)
        (iteratedKernel_locallyRankOne (complexFibreMap C σ) _
          (pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ M
            ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM)) ps)
        (G ps) (G (q :: ps)))
    (h4 : ∀ (q : ComplexRationalPoint C σ) (ps : List (ComplexRationalPoint C σ)) (hq : q ∉ ps),
      coreNorm (FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore C σ hSmooth P A
          hConnected _ cB ps q hq)
        (pointQuotientDetFibreEquiv C σ q
          (iteratedKernel (complexFibreMap C σ) (complexLine C σ
            (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p) M)) ps)
          (iteratedKernel_locallyRankOne (complexFibreMap C σ) _
            (pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ M
              ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hM)) ps)
          ((topExteriorTransport (S q ps).eQ).symm (detVector oneBasis))) =
        d.κ (listDownDiv D ps) q)
    (cIn : d.GagaAt (listDownDiv D (primeHorizontalOrderedPoints C (Eₚ) σ))
      (pointH C σ (complexLine C σ M) 0) (pointH C σ (complexLine C σ M) 1))
    (hT : ∀ x, cIn.chi (horizontalPositiveTransport C σ hregular hdim p hp M hM x) =
      (G (primeHorizontalOrderedPoints C (Eₚ) σ)).chi x)
    (η : FiniteSignedNormCore.actualRRNormPacket C σ (complexLine C σ M))
    (h0 : cIn.scalar η.val = νs (listDownDiv D (primeHorizontalOrderedPoints C (Eₚ) σ))) :
    (G []).scalar (FiniteSignedHorizontalNorm.actualRRHorizontalPositiveNorm C σ hSmooth P A
        hConnected hregular hdim p hp M hM cB η).val = νs D := by
  have hin := InsertionData.GagaAt.scalar_of_chi (G (primeHorizontalOrderedPoints C (Eₚ) σ)) cIn
    _ hT η.val
  exact actualRROrderedUpNorm_scalar_eq_system C σ hSmooth P A hConnected d _ _ cB D hνs G S h4
    (Eₚ) (FiniteSignedNormCore.actualRRPullNorm C σ
      (horizontalPositiveTransport C σ hregular hdim p hp M hM) η) (hin.trans h0)

end HorizontalNegative

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRHorizontalNegativeNorm_scalar_eq_system
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRHorizontalPositiveNorm_scalar_eq_system
