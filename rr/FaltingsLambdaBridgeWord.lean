import FaltingsLambdaBridgeFold
import FaltingsRRActualHorizontalPowerHeadTransport

/-! # λ-metric bridge (follow-up 39): the outer recursion and the bridge theorem

Part 3. Inputs: the classical GAGA citation `FaltingsGagaDeltaFunctor` (rr/FaltingsLambdaBridgeGaga.lean)
and the fibre matching `FaltingsFoldFibreMatching` (item (4), defined here).

* `foldTailDivisor` (the analytic divisor `Σ_{p ∈ ps} a_p · Σ_{x ∈ p(ℂ)} x` of the word `Tail[a, ps]`),
  `foldTailDivisor_toList` (= `actualRRDivisorAtPlace` for the fixed word), `foldLine_tail`,
  `foldLine_divisor`, `foldLine_signed`;
* **`FaltingsFoldFibreMatching`** (item (4), a named hypothesis — see below);
* **`FaltingsGagaDeltaFunctor.rescale`**, `rescale_eQ`: the `ℂˣ`-symmetry of the GAGA structure —
  every field of `FaltingsGagaDeltaFunctor` is linear, so scaling all comparisons and fibre
  coordinates by `c` gives another instance, under which the fibre element of coordinate `1` is
  divided by `c` while `d.κ` is fixed: the fibre matching is NOT a consequence of GAGA functoriality;
* `signedPower_gaga_scalar` (one signed power `O(z·p)`, through the fold's carrier casts
  `faltingsLambdaPowerTailNorm`), **`word_gaga_scalar`** (step (3): induction over the word via the
  public `faltingsLambdaFold_nil/insertH/insertV`), and
* **`actualRRGreenLambdaNorm_gaga_scalar`**: GAGA scalar of `actualRRGreenLambdaNorm … D w`
  `= exp(−D_w · χ_geom(D)) · ν(D ⊗_w ℂ)`, for every Theorem-1 system `ν` with `ν 0` = GAGA scalar of
  the base norm `ν0 w` on `λ(O)`. -/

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
local macro "verticalHead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "lambdaFold%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headTransport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPowerHeadTransport
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "orderedIso%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))



namespace ArithCoh.Faltings.RiemannRochConstruction

section Divisors

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) (σ : K →+* ℂ)

/-- The analytic divisor of the word `Tail[a, ps] = ⊗_{p ∈ ps} O(a_p · p)` at `σ`:
`Σ_{p ∈ ps} a_p · Σ_{x ∈ p(ℂ)} x` (vertical primes contribute `0`). -/
def foldTailDivisor (a : (actualLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((actualLines% actualRRPrime) C)) : ComplexRationalPoint C σ →₀ ℤ :=
  (ps.map fun p => a p • pointsDivisor (actualRRPrimeComplexPoints C hregular hdim σ p)).sum

theorem foldTailDivisor_nil (a : (actualLines% actualRRPrime) C →₀ ℤ) :
    foldTailDivisor C hregular hdim σ a [] = 0 := by
  simp [foldTailDivisor]

theorem foldTailDivisor_cons (a : (actualLines% actualRRPrime) C →₀ ℤ)
    (p : (actualLines% actualRRPrime) C) (ps : List ((actualLines% actualRRPrime) C)) :
    foldTailDivisor C hregular hdim σ a (p :: ps) =
      a p • pointsDivisor (actualRRPrimeComplexPoints C hregular hdim σ p) +
        foldTailDivisor C hregular hdim σ a ps := by
  simp [foldTailDivisor]

/-- For the fold's fixed word, the divisor is `D ⊗_σ ℂ`. -/
theorem foldTailDivisor_toList (D : (actualLines% actualRRDivisor) C) :
    foldTailDivisor C hregular hdim σ D.1 D.1.support.toList =
      actualRRDivisorAtPlace C hregular hdim σ D := by
  unfold foldTailDivisor actualRRDivisorAtPlace
  exact Finset.sum_map_toList _ _

theorem actualRRPrimeComplexPoints_divisor (p : (actualLines% actualRRPrime) C)
    (hp : (C.f p.1).asIdeal = ⊥) :
    letI : IsIntegral ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp).D :=
      (actualLines% actualRRPrimeClosure_isIntegral) C p
    pointsDivisor (actualRRPrimeComplexPoints C hregular hdim σ p) =
      pointsDivisor (X := ComplexRationalPoint C σ)
        (primeHorizontalOrderedPoints C ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp) σ) := by
  simp only [actualRRPrimeComplexPoints, dif_pos hp]
  congr 1
  exact List.map_id'' (fun _ => rfl) _

end Divisors

section Lines

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} [IsIntegral C.X]
  {hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y)}
  {hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2} {σ : K →+* ℂ}
local notation "Tail[" d "," ps "]" => (actualLines% actualRRFiniteSheafList) C hregular hdim d ps

/-- The fold line of a signed power `O(z · p) ⊗ T` of a horizontal prime. -/
theorem foldLine_signed (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
    (a : (actualLines% actualRRPrime) C →₀ ℤ) (ps : List ((actualLines% actualRRPrime) C))
    {E : ComplexRationalPoint C σ →₀ ℤ}
    (hE : FoldLine C hregular hdim σ (complexLine C σ (Tail[a,ps])) E) :
    letI : IsIntegral ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp).D :=
      (actualLines% actualRRPrimeClosure_isIntegral) C p
    ∀ z : ℤ, FoldLine C hregular hdim σ
      (complexLine C σ (sheafTensor ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z)
        (Tail[a,ps])))
      (E + z • pointsDivisor (X := ComplexRationalPoint C σ)
        (primeHorizontalOrderedPoints C ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp) σ))
  | .ofNat n => (foldLine_powerPos p hp a ps hE n).congr (by
      rw [posPowDiv_eq, Int.ofNat_eq_natCast])
  | .negSucc n => (foldLine_powerNeg p hp a ps hE (n + 1)).congr (by
      rw [negPowDiv_eq, Int.negSucc_eq, neg_smul, ← sub_eq_add_neg]
      push_cast
      rfl)

/-- **The fold lines of the words**: `Tail[a, ps]` has divisor `foldTailDivisor a ps`. -/
theorem foldLine_tail (a : (actualLines% actualRRPrime) C →₀ ℤ) :
    ∀ ps : List ((actualLines% actualRRPrime) C),
      FoldLine C hregular hdim σ (complexLine C σ (Tail[a,ps]))
        (foldTailDivisor C hregular hdim σ a ps)
  | [] => (FoldLine.unit (C := C) (hregular := hregular) (hdim := hdim) (σ := σ)).congr
      (foldTailDivisor_nil C hregular hdim σ a).symm
  | p :: ps => by
    by_cases hp : (C.f p.1).asIdeal = ⊥
    · exact (foldLine_signed p hp a ps (foldLine_tail a ps) (a p)).congr (by
        rw [foldTailDivisor_cons, actualRRPrimeComplexPoints_divisor C hregular hdim σ p hp, add_comm])
    · exact FoldLine.comap _ (FoldSheafMap.vertical a p hp ps) ((foldLine_tail a ps).congr (by
        rw [foldTailDivisor_cons, actualRRPrimeComplexPoints_vertical C hregular hdim σ p hp,
          pointsDivisor_nil, smul_zero, zero_add]))

/-- The fold line of `O(D)` at `σ`, with divisor `D ⊗_σ ℂ`. -/
theorem foldLine_divisor (D : (actualLines% actualRRDivisor) C) :
    FoldLine C hregular hdim σ (complexLine C σ ((actualLines% actualRRDivisorSheaf) C hregular hdim D))
      (actualRRDivisorAtPlace C hregular hdim σ D) :=
  (foldLine_tail D.1 D.1.support.toList).congr (foldTailDivisor_toList C hregular hdim σ D)

end Lines

section Matching

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
/- The instance constants of the fold's own module (rr/FaltingsRRActualFiniteSignedHorizontalNorm.lean),
so that the determinant lines here and in the fold carry syntactically the same `HasExt` proofs. -/
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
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
local notation "Tail[" a "," ps "]" => (actualLines% actualRRFiniteSheafList) C hregular hdim a ps
local notation "Pow[" p "," s "," n "]" => (actualLines% actualRRPrimePower) C hregular hdim p s n

/-- **Item (4) of the bridge, the fibre matching (NOT a consequence of `FaltingsGagaDeltaFunctor`;
see `FaltingsGagaDeltaFunctor.rescale`).** For every horizontal prime `p`, every word, every power
and every fold line of the power tail, the fold's Green point cores (`actualRRPrimePowerTailPointCore`
on `O(−n·p) ⊗ T`, `actualRRHorizontalHeadUpperCore` on `P_p ⊗ O(n·p) ⊗ T`, and their suffix
twists `actualRRDistinctSuffixPointCore`) take the value `d.κ (E − Σ ps) q` on the fibre element whose
GAGA fibre coordinate is `1`. Classically: the fold's Green core is the Arakelov metric of `O(E)`
at `q` (`‖1‖ = Π G(y,q)^{E y}` off `supp E`, with the residue normalization at `q ∈ supp E`), read
through the analytification of the fibre `N|_q` in MDol's chart at `q`. -/
def FaltingsFoldFibreMatching : Prop :=
  (∀ (p : (actualLines% actualRRPrime) C) (_hp : (C.f p.1).asIdeal = ⊥)
      (a : (actualLines% actualRRPrime) C →₀ ℤ) (ps : List ((actualLines% actualRRPrime) C))
      (n : ℕ) (E : ComplexRationalPoint C σ →₀ ℤ)
      (h : FoldLine C hregular hdim σ (complexLine C σ (sheafTensor (Pow[p,false,n]) (Tail[a,ps]))) E),
    FoldFibreMatchingAt C σ hSmooth P A hConnected hregular hdim Γ
      (complexLine C σ (sheafTensor (Pow[p,false,n]) (Tail[a,ps])))
      (pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ _
        ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p false n)
        ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps)))
      (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected p false n a ps)
      E h) ∧
  (∀ (p : (actualLines% actualRRPrime) C) (_hp : (C.f p.1).asIdeal = ⊥)
      (a : (actualLines% actualRRPrime) C →₀ ℤ) (ps : List ((actualLines% actualRRPrime) C))
      (n : ℕ) (E : ComplexRationalPoint C σ →₀ ℤ)
      (h : FoldLine C hregular hdim σ (complexLine C σ (sheafTensor
        ((actualLines% actualRRPrimePositive) C hregular hdim p)
        (sheafTensor (Pow[p,true,n]) (Tail[a,ps])))) E),
    FoldFibreMatchingAt C σ hSmooth P A hConnected hregular hdim Γ
      (complexLine C σ (sheafTensor ((actualLines% actualRRPrimePositive) C hregular hdim p)
        (sheafTensor (Pow[p,true,n]) (Tail[a,ps]))))
      (pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ _
        ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
        (sheafTensor_locallyRankOne _ _
          ((actualLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
          ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))))
      (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected p true a ps n)
      E h)

end Matching

section Rescale

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} [IsIntegral C.X]
  {hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y)}
  {hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2} {σ : K →+* ℂ}
  {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  {d : InsertionData (ComplexRationalPoint C σ) AL AΩ}

/-- **The `ℂˣ`-symmetry of the GAGA structure.** Multiplying every comparison (and every fibre
coordinate `eQ`) by one unit `c` gives again a `FaltingsGagaDeltaFunctor`: all its fields are linear
conditions. Under this symmetry the fibre element of coordinate `1` is divided by `c`
(`rescale_eQ`), so the fibre matching `FaltingsFoldFibreMatching` (whose right side `d.κ` does not
move) cannot follow from the GAGA fields: it pins the normalisation `‖c‖ = 1`. -/
def FaltingsGagaDeltaFunctor.rescale (Γ : FaltingsGagaDeltaFunctor C hregular hdim σ d) (c : ℂˣ) :
    FaltingsGagaDeltaFunctor C hregular hdim σ d where
  gaga N E h := ⟨(Γ.gaga N E h).e0.trans (LinearEquiv.smulOfUnit c),
    (Γ.gaga N E h).e1.trans (LinearEquiv.smulOfUnit c)⟩
  natural₀ f hf E h h' := LinearMap.ext fun x => by
    have hx := LinearMap.congr_fun (Γ.natural₀ f hf E h h') x
    change (c : ℂ) • (Γ.gaga _ E h').e0 (cohomologyLinearMap _ f 0 x) = (c : ℂ) • (Γ.gaga _ E h).e0 x
    exact congrArg ((c : ℂ) • ·) hx
  natural₁ f hf E h h' := LinearMap.ext fun x => by
    have hx := LinearMap.congr_fun (Γ.natural₁ f hf E h h') x
    change (c : ℂ) • (Γ.gaga _ E h').e1 (cohomologyLinearMap _ f 1 x) = (c : ℂ) • (Γ.gaga _ E h).e1 x
    exact congrArg ((c : ℂ) • ·) hx
  delta N E p hN h :=
    { eQ := (Γ.delta N E p hN h).eQ.trans (LinearEquiv.smulOfUnit c)
      sf := LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (Γ.delta N E p hN h).sf x
        change (c : ℂ) • (Γ.gaga _ E h).e0 _ = d.incL E p ((c : ℂ) • (Γ.gaga _ _ (FoldLine.down p h)).e0 x)
        rw [map_smul]
        exact congrArg ((c : ℂ) • ·) hx
      sq := LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (Γ.delta N E p hN h).sq x
        change (c : ℂ) • (Γ.delta N E p hN h).eQ _ = d.lead E p ((c : ℂ) • (Γ.gaga _ E h).e0 x)
        rw [map_smul]
        exact congrArg ((c : ℂ) • ·) hx
      sδ := LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (Γ.delta N E p hN h).sδ x
        change (c : ℂ) • (Γ.gaga _ _ (FoldLine.down p h)).e1 _ =
          d.anDelta E p ((c : ℂ) • (Γ.delta N E p hN h).eQ x)
        rw [map_smul]
        exact congrArg ((c : ℂ) • ·) hx
      sh := LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (Γ.delta N E p hN h).sh x
        change (c : ℂ) • (Γ.gaga _ E h).e1 _ =
          (d.incΩ E p).dualMap ((c : ℂ) • (Γ.gaga _ _ (FoldLine.down p h)).e1 x)
        rw [map_smul]
        exact congrArg ((c : ℂ) • ·) hx }

/-- The fibre coordinates of the rescaled structure are `c` times the old ones. -/
theorem FaltingsGagaDeltaFunctor.rescale_eQ (Γ : FaltingsGagaDeltaFunctor C hregular hdim σ d)
    (c : ℂˣ) (N : (complexFibre C σ).Modules) (E : ComplexRationalPoint C σ →₀ ℤ)
    (p : ComplexRationalPoint C σ) (hN : LocallyRankOne N)
    (h : FoldLine C hregular hdim σ N E) (v) :
    ((Γ.rescale c).delta N E p hN h).eQ v = (c : ℂ) * (Γ.delta N E p hN h).eQ v := rfl

end Rescale

section OnePlace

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
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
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
  (w : InfinitePlace K)
  {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  {e : InsertionData (ComplexRationalPoint C w.embedding) AL AΩ}
  (Γ : FaltingsGagaDeltaFunctor C hregular hdim w.embedding e)

local notation "fold" => (lambdaFold% actualRRFiniteSignedNormList) C w.embedding hSmooth (P w)
  (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w)
local notation "Tail[" a "," ps "]" => (actualLines% actualRRFiniteSheafList) C hregular hdim a ps
local notation "Eₚ[" p "," hp "]" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "Σ[" p "," hp "]" => pointsDivisor (X := ComplexRationalPoint C w.embedding)
  (primeHorizontalOrderedPoints C ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp)
    w.embedding)

set_option maxHeartbeats 1000000 in
include hν0Hom hν0Pos in
/-- **One signed power `O(z·p)` of a horizontal prime in front of the word**, under GAGA: the fold's
`faltingsLambdaPowerTailNorm … z` moves the GAGA scalar from `ν E` to `ν (E + z · Σ_{x ∈ p(ℂ)} x)`. -/
theorem signedPower_gaga_scalar {νs : (ComplexRationalPoint C w.embedding →₀ ℤ) → ℝ}
    (hνs : e.IsSystem νs)
    (hmatch : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsFoldFibreMatching C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim Γ)
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
    (a : (actualLines% actualRRPrime) C →₀ ℤ) (ps : List ((actualLines% actualRRPrime) C))
    {E : ComplexRationalPoint C w.embedding →₀ ℤ}
    (hE : FoldLine C hregular hdim w.embedding (complexLine C w.embedding (Tail[a,ps])) E)
    (hη : (Γ.gaga _ E hE).scalar (fold a ps).val = νs E) (z : ℤ) :
    letI : IsIntegral (Eₚ[p,hp]).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
    (Γ.gaga (complexLine C w.embedding
        (sheafTensor ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p z) (Tail[a,ps])))
      (E + z • Σ[p,hp]) (foldLine_signed p hp a ps hE z)).scalar
      (faltingsLambdaPowerTailNorm C hregular hdim hSmooth w (P w) (A w) (hConnected w) p hp a ps
        (fold a ps) z).val = νs (E + z • Σ[p,hp]) := by
  letI : IsIntegral (Eₚ[p,hp]).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
  letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
  cases z with
  | ofNat n =>
    have heq : posPowDiv E (primeHorizontalOrderedPoints C (Eₚ[p,hp]) w.embedding) n =
        E + (Int.ofNat n) • Σ[p,hp] := by rw [posPowDiv_eq, Int.ofNat_eq_natCast]
    have hpos := powerPos_scalar Γ p hp hνs a ps hE
      (fun n q => actualRRHorizontalHeadUpperCore C hregular hdim w.embedding hSmooth (P w) (A w)
        (hConnected w) p true a ps n q)
      (fun n h => hmatch.2 p hp a ps n _ h) (fold a ps) hη
      (fun n => FiniteSignedHorizontalNorm.actualRRHorizontalPowerTailNorm C w.embedding hSmooth
        (P w) (A w) (hConnected w) hregular hdim p hp true a ps (fold a ps) n) rfl
      (fun n => (headTransport% actualRRPowerTailPacket_succ_true) C hregular hdim w.embedding hSmooth
        (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) (instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm C w.embedding) p hp a ps n) n
    refine (Γ.scalar_heq (fun M => complexLine C w.embedding (sheafTensor M (Tail[a,ps])))
      (faltingsLambdaIntegerPrime_ofNat C hregular hdim p n)
      (foldLine_signed p hp a ps hE (Int.ofNat n))
      ((foldLine_powerPos p hp a ps hE n).congr heq) _ _
      (faltingsLambdaPowerTailNorm_ofNat_heq C hregular hdim hSmooth w (P w) (A w) (hConnected w)
        p hp a ps (fold a ps) n)).trans ?_
    rw [← Γ.scalar_congr (foldLine_powerPos p hp a ps hE n) _ heq, hpos, heq]
  | negSucc n =>
    have heq : negPowDiv E (primeHorizontalOrderedPoints C (Eₚ[p,hp]) w.embedding) (n + 1) =
        E + (Int.negSucc n) • Σ[p,hp] := by
      rw [negPowDiv_eq, Int.negSucc_eq, neg_smul, ← sub_eq_add_neg]
      push_cast
      rfl
    have hneg := powerNeg_scalar Γ p hp hνs a ps hE
      (fun n h => hmatch.1 p hp a ps n _ h) (fold a ps) hη
      (fun n => FiniteSignedHorizontalNorm.actualRRHorizontalPowerTailNorm C w.embedding hSmooth
        (P w) (A w) (hConnected w) hregular hdim p hp false a ps (fold a ps) n) rfl
      (fun n => (headTransport% actualRRPowerTailPacket_succ_false) C hregular hdim w.embedding
        hSmooth (P w) (A w) (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) (instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm C w.embedding) p hp a ps n)
      (n + 1)
    refine (Γ.scalar_heq (fun M => complexLine C w.embedding (sheafTensor M (Tail[a,ps])))
      (faltingsLambdaIntegerPrime_negSucc C hregular hdim p n)
      (foldLine_signed p hp a ps hE (Int.negSucc n))
      ((foldLine_powerNeg p hp a ps hE (n + 1)).congr heq) _ _
      (faltingsLambdaPowerTailNorm_negSucc_heq C hregular hdim hSmooth w (P w) (A w) (hConnected w)
        p hp a ps (fold a ps) n)).trans ?_
    rw [← Γ.scalar_congr (foldLine_powerNeg p hp a ps hE (n + 1)) _ heq, hneg, heq]

set_option maxHeartbeats 2000000 in
include hν0Hom hν0Pos in
/-- **Step (3), the outer recursion**: along every word `ps`, the GAGA scalar of the fold's norm
`actualRRFiniteSignedNormList … a ps` on `λ(Tail[a, ps])` is the Theorem-1 system at the word's
divisor, for every system `ν` normalised at `O` by the base norm. -/
theorem word_gaga_scalar {νs : (ComplexRationalPoint C w.embedding →₀ ℤ) → ℝ}
    (hνs : e.IsSystem νs)
    (hmatch : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsFoldFibreMatching C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim Γ)
    (h0 : (Γ.gaga (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) 0
      FoldLine.unit).scalar (ν0 w) = νs 0)
    (a : (actualLines% actualRRPrime) C →₀ ℤ) :
    ∀ ps : List ((actualLines% actualRRPrime) C),
      (Γ.gaga (complexLine C w.embedding (Tail[a,ps])) (foldTailDivisor C hregular hdim w.embedding a ps)
        (foldLine_tail a ps)).scalar (fold a ps).val =
        νs (foldTailDivisor C hregular hdim w.embedding a ps)
  | [] => by
    rw [faltingsLambdaFold_nil C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos w a,
      Γ.scalar_congr (foldLine_tail a []) ((foldLine_tail a []).congr
        (foldTailDivisor_nil C hregular hdim w.embedding a)) (foldTailDivisor_nil C hregular hdim w.embedding a)]
    exact h0.trans (congrArg νs (foldTailDivisor_nil C hregular hdim w.embedding a).symm)
  | p :: ps => by
    have ih := word_gaga_scalar hνs hmatch h0 a ps
    by_cases hp : (C.f p.1).asIdeal = ⊥
    · letI : IsIntegral (Eₚ[p,hp]).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
      have hdiv : foldTailDivisor C hregular hdim w.embedding a (p :: ps) =
          foldTailDivisor C hregular hdim w.embedding a ps + a p • Σ[p,hp] := by
        rw [foldTailDivisor_cons, actualRRPrimeComplexPoints_divisor C hregular hdim w.embedding p hp,
          add_comm]
      rw [faltingsLambdaFold_insertH C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos w a p ps hp]
      refine (Γ.scalar_heq (fun M => complexLine C w.embedding M)
        (faltingsLambdaTail_cons C hregular hdim a p ps) (foldLine_tail a (p :: ps))
        ((foldLine_signed p hp a ps (foldLine_tail a ps) (a p)).congr hdiv.symm) _ _
        (faltingsLambdaSignedPowerNorm_heq C hregular hdim hSmooth w (P w) (A w) (hConnected w)
          p hp a ps (fold a ps))).trans ?_
      rw [Γ.scalar_congr _ (foldLine_signed p hp a ps (foldLine_tail a ps) (a p)) hdiv,
        signedPower_gaga_scalar C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos w Γ hνs hmatch
          p hp a ps (foldLine_tail a ps) ih (a p), hdiv]
    · have hdiv : foldTailDivisor C hregular hdim w.embedding a (p :: ps) =
          foldTailDivisor C hregular hdim w.embedding a ps := by
        rw [foldTailDivisor_cons, actualRRPrimeComplexPoints_vertical C hregular hdim w.embedding p hp,
          pointsDivisor_nil, smul_zero, zero_add]
      refine (Γ.scalar_congr (foldLine_tail a (p :: ps)) ((foldLine_tail a (p :: ps)).congr hdiv)
        hdiv _).trans ?_
      refine (Γ.scalar_iso' ((verticalHead% actualRRFiniteSheafList_vertical_consPullbackIso)
          C hregular hdim w.embedding a p hp ps) (FoldSheafMap.vertical a p hp ps) _
        ((foldLine_tail a (p :: ps)).congr hdiv) (foldLine_tail a ps) (fold a ps).val
        (fold a (p :: ps)).val (fun t => faltingsLambdaFold_insertV C hregular hdim hSmooth P A
          hConnected ν0 hν0Hom hν0Pos w a p ps hp t)).trans ?_
      exact ih.trans (congrArg νs hdiv.symm)

include hν0Hom hν0Pos in
/-- **The λ-metric bridge (steps (1)–(4)).** Read through the classical GAGA comparison
`FaltingsGagaDeltaFunctor` (GAGA for the fold's line bundles as an isomorphism of δ-functors
compatible with Serre duality), and given the fibre matching `FaltingsFoldFibreMatching` (item (4)),
the FRR metric of `O(D)` at the place `w` is `exp(−D_w · χ_geom(D))` times the Theorem-1 metric of
`D ⊗_w ℂ`, for every Theorem-1 system `ν` normalised at `O` by the base norm `ν0 w`. -/
theorem actualRRGreenLambdaNorm_gaga_scalar (D : (actualLines% actualRRDivisor) C)
    {νs : (ComplexRationalPoint C w.embedding →₀ ℤ) → ℝ} (hνs : e.IsSystem νs)
    (hmatch : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsFoldFibreMatching C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim Γ)
    (h0 : (Γ.gaga (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) 0
      FoldLine.unit).scalar (ν0 w) = νs 0) :
    (Γ.gaga (complexLine C w.embedding ((actualLines% actualRRDivisorSheaf) C hregular hdim D))
        (actualRRDivisorAtPlace C hregular hdim w.embedding D) (foldLine_divisor D)).scalar
      (actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D w) =
      Real.exp (-D.2 w * actualRRGeometricEuler C hregular hdim D) *
        νs (actualRRDivisorAtPlace C hregular hdim w.embedding D) := by
  rw [actualRRGreenLambdaNorm_scalar C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D w e]
  congr 1
  exact (Γ.scalar_congr (foldLine_divisor D) (foldLine_tail D.1 D.1.support.toList)
    (foldTailDivisor_toList C hregular hdim w.embedding D).symm _).trans
    ((word_gaga_scalar C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos w Γ hνs hmatch h0
      D.1 D.1.support.toList).trans
      (congrArg νs (foldTailDivisor_toList C hregular hdim w.embedding D)))

end OnePlace

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.foldLine_tail
#print axioms ArithCoh.Faltings.RiemannRochConstruction.foldLine_divisor
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaDeltaFunctor.rescale
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaDeltaFunctor.rescale_eQ
#print axioms ArithCoh.Faltings.RiemannRochConstruction.signedPower_gaga_scalar
#print axioms ArithCoh.Faltings.RiemannRochConstruction.word_gaga_scalar
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenLambdaNorm_gaga_scalar
