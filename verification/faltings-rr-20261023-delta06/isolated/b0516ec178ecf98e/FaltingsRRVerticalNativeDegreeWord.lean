import FaltingsRRVerticalNativeDegreeTensor
import FaltingsRRActualNativeDivisorDegree
import FaltingsRRActualVerticalSelfRestrictionDegree
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-! Exact native restriction degree of the SAME
signed prime-power/list word used by the actual line and finite06 norm.
The conclusion is a sum of actual prime restriction degrees, not yet the
actual I04 local-length evaluation. No support reorder or Pic-class equality
is used. All tensor comparisons are original sheaf/frame isomorphisms. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped Classical
local macro "nativeWordLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nativeWordDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nativeWordRestriction%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (p : (nativeWordLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "V" => (nativeWordDegree% actualRRNativeVerticalScheme) C p hp
local notation "v" => (nativeWordDegree% actualRRVerticalPlace) C p hp
local notation "hx" => (nativeWordDegree% actualRRVerticalPlace_image) C p hp
local notation "iV" => originalVerticalComponentImmersion C p v hx

/-- Native restriction along the original component immersion, with the
independently defined geometric degree. -/
def actualRRNativeRestrictionDegree (L : C.X.Modules) (hL : LocallyRankOne L) : ℤ :=
  (nativeWordDegree% actualRRNativeLineDegree) C p hp
    ((Scheme.Modules.pullback iV).obj L) (pullback_locallyRankOne iV L hL)

theorem actualRRNativeRestrictionDegree_iso
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (e : L ≅ M) :
    actualRRNativeRestrictionDegree C p hp L hL =
      actualRRNativeRestrictionDegree C p hp M hM :=
  actualRRNativeLineDegree_iso C p hp _ _ _ _ ((Scheme.Modules.pullback iV).mapIso e)

theorem actualRRNativeRestrictionDegree_unit :
    actualRRNativeRestrictionDegree C p hp (SheafOfModules.unit C.X.ringCatSheaf)
      ((nativeWordLines% actualRRUnit_locallyRankOne) C) = 0 := by
  unfold actualRRNativeRestrictionDegree
  rw [actualRRNativeLineDegree_iso C p hp _ _ _ (originalUnit_locallyRankOne V)
    (pullbackUnitIso iV)]
  exact actualRRNativeLineDegree_unit C p hp

theorem actualRRNativeRestrictionDegree_tensor
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    actualRRNativeRestrictionDegree C p hp (sheafTensor L M)
      (sheafTensor_locallyRankOne L M hL hM) =
    actualRRNativeRestrictionDegree C p hp L hL +
      actualRRNativeRestrictionDegree C p hp M hM := by
  let c := commonFrames L M hL hM
  let e : (Scheme.Modules.pullback iV).obj (sheafTensor L M) ≅
      sheafTensor ((Scheme.Modules.pullback iV).obj L)
        ((Scheme.Modules.pullback iV).obj M) :=
    originalTensorPullbackIso iV c.U c.A c.B c.iSup_eq_top
  unfold actualRRNativeRestrictionDegree
  rw [actualRRNativeLineDegree_iso C p hp _ _ _
    (sheafTensor_locallyRankOne _ _ (pullback_locallyRankOne iV L hL)
      (pullback_locallyRankOne iV M hM)) e]
  exact actualRRNativeLineDegree_tensor C p hp _ _ _ _

section SignedWord
variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- Each coefficient is the actual restriction of the fixed inverse ideal. -/
def actualRRNativePrimeRestrictionDegree (q : (nativeWordLines% actualRRPrime) C) : ℤ :=
  actualRRNativeRestrictionDegree C p hp
    ((nativeWordLines% actualRRPrimePositive) C hregular hdim q)
    ((nativeWordLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q)

/-- Negative degree follows from the SAME fixed ideal/inverse evaluation. -/
theorem actualRRNativeNegativeRestrictionDegree (q : (nativeWordLines% actualRRPrime) C) :
    actualRRNativeRestrictionDegree C p hp
      ((nativeWordLines% actualRRPrimeNegative) C q)
      ((nativeWordLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim q) =
    -actualRRNativePrimeRestrictionDegree C p hp hregular hdim q := by
  let N := (nativeWordLines% actualRRPrimeNegative) C q
  let P := (nativeWordLines% actualRRPrimePositive) C hregular hdim q
  let hN := (nativeWordLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim q
  let hP := (nativeWordLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q
  have ht := actualRRNativeRestrictionDegree_tensor C p hp N P hN hP
  have hi := actualRRNativeRestrictionDegree_iso C p hp (sheafTensor N P)
    (SheafOfModules.unit C.X.ringCatSheaf) (sheafTensor_locallyRankOne N P hN hP)
    ((nativeWordLines% actualRRUnit_locallyRankOne) C)
    ((nativeWordLines% actualRRPrimeNegativePositiveIso) C hregular hdim q)
  rw [actualRRNativeRestrictionDegree_unit] at hi
  change actualRRNativeRestrictionDegree C p hp N hN =
    -actualRRNativeRestrictionDegree C p hp P hP
  omega

/-- Literal recursion on the chosen positive OR negative repeated factor. -/
theorem actualRRNativePrimePowerRestrictionDegree
    (q : (nativeWordLines% actualRRPrime) C) (positive : Bool) (n : ℕ) :
    actualRRNativeRestrictionDegree C p hp
      ((nativeWordLines% actualRRPrimePower) C hregular hdim q positive n)
      ((nativeWordLines% actualRRPrimePower_locallyRankOne) C hregular hdim q positive n) =
    (n : ℤ) * (if positive then actualRRNativePrimeRestrictionDegree C p hp hregular hdim q
      else -actualRRNativePrimeRestrictionDegree C p hp hregular hdim q) := by
  induction n with
  | zero =>
      change actualRRNativeRestrictionDegree C p hp
        (SheafOfModules.unit C.X.ringCatSheaf)
        ((nativeWordLines% actualRRUnit_locallyRankOne) C) = _
      rw [actualRRNativeRestrictionDegree_unit]
      simp
  | succ n ih =>
      cases positive with
      | false =>
          change actualRRNativeRestrictionDegree C p hp
            (sheafTensor ((nativeWordLines% actualRRPrimeNegative) C q)
              ((nativeWordLines% actualRRPrimePower) C hregular hdim q false n))
            (sheafTensor_locallyRankOne _ _
              ((nativeWordLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim q)
              ((nativeWordLines% actualRRPrimePower_locallyRankOne) C hregular hdim q false n)) = _
          rw [actualRRNativeRestrictionDegree_tensor C p hp
            ((nativeWordLines% actualRRPrimeNegative) C q)
            ((nativeWordLines% actualRRPrimePower) C hregular hdim q false n)
            ((nativeWordLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim q)
            ((nativeWordLines% actualRRPrimePower_locallyRankOne) C hregular hdim q false n),
            actualRRNativeNegativeRestrictionDegree C p hp hregular hdim q, ih]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          ring
      | true =>
          change actualRRNativeRestrictionDegree C p hp
            (sheafTensor ((nativeWordLines% actualRRPrimePositive) C hregular hdim q)
              ((nativeWordLines% actualRRPrimePower) C hregular hdim q true n))
            (sheafTensor_locallyRankOne _ _
              ((nativeWordLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q)
              ((nativeWordLines% actualRRPrimePower_locallyRankOne) C hregular hdim q true n)) = _
          rw [actualRRNativeRestrictionDegree_tensor C p hp
            ((nativeWordLines% actualRRPrimePositive) C hregular hdim q)
            ((nativeWordLines% actualRRPrimePower) C hregular hdim q true n)
            ((nativeWordLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q)
            ((nativeWordLines% actualRRPrimePower_locallyRankOne) C hregular hdim q true n), ih]
          change actualRRNativePrimeRestrictionDegree C p hp hregular hdim q +
            (n : ℤ) * actualRRNativePrimeRestrictionDegree C p hp hregular hdim q = _
          simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
          ring

theorem actualRRNativeIntegerPrimeRestrictionDegree
    (q : (nativeWordLines% actualRRPrime) C) (z : ℤ) :
    actualRRNativeRestrictionDegree C p hp
      ((nativeWordLines% actualRRIntegerPrimeSheaf) C hregular hdim q z)
      ((nativeWordLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim q z) =
    z * actualRRNativePrimeRestrictionDegree C p hp hregular hdim q := by
  cases z with
  | ofNat n =>
      simpa only [↓reduceIte] using
        actualRRNativePrimePowerRestrictionDegree C p hp hregular hdim q true n
  | negSucc n =>
      have h := actualRRNativePrimePowerRestrictionDegree C p hp hregular hdim q false (n + 1)
      simpa only [Bool.false_eq_true, ↓reduceIte, Int.negSucc_eq, Int.natCast_add,
        Int.natCast_one, neg_mul, mul_neg] using h

/-- Restriction degree of exactly the literal fixed word, including repeats.
There is no permutation or presentation-descent hypothesis. -/
theorem actualRRNativeFiniteWordRestrictionDegree
    (d : (nativeWordLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((nativeWordLines% actualRRPrime) C)) :
    actualRRNativeRestrictionDegree C p hp
      ((nativeWordLines% actualRRFiniteSheafList) C hregular hdim d ps)
      ((nativeWordLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps) =
    (ps.map (fun q => d q * actualRRNativePrimeRestrictionDegree C p hp hregular hdim q)).sum := by
  induction ps with
  | nil =>
      exact actualRRNativeRestrictionDegree_unit C p hp
  | cons q qs ih =>
      change actualRRNativeRestrictionDegree C p hp
        (sheafTensor ((nativeWordLines% actualRRIntegerPrimeSheaf) C hregular hdim q (d q))
          ((nativeWordLines% actualRRFiniteSheafList) C hregular hdim d qs))
        (sheafTensor_locallyRankOne _ _
          ((nativeWordLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim q (d q))
          ((nativeWordLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d qs)) = _
      rw [actualRRNativeRestrictionDegree_tensor C p hp
        ((nativeWordLines% actualRRIntegerPrimeSheaf) C hregular hdim q (d q))
        ((nativeWordLines% actualRRFiniteSheafList) C hregular hdim d qs)
        ((nativeWordLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim q (d q))
        ((nativeWordLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d qs),
        actualRRNativeIntegerPrimeRestrictionDegree C p hp hregular hdim q (d q), ih]
      rfl

/-- Direct readback on the already defined actual divisor restriction. -/
theorem actualRRNativeDivisorRestrictionDegree_word
    (D : (nativeWordLines% actualRRDivisor) C) :
    (nativeWordRestriction% actualRRNativeDivisorRestrictionDegree) C hregular hdim D p hp =
    (D.1.support.toList.map
      (fun q => D.1 q * actualRRNativePrimeRestrictionDegree C p hp hregular hdim q)).sum :=
  actualRRNativeFiniteWordRestrictionDegree C p hp hregular hdim D.1 D.1.support.toList
/-- On a singleton divisor this is the fixed positive prime restriction,
including the two actual unit factors in the original signed-word definition. -/
theorem actualRRNativeFinitePrimeRestrictionDegree
    (q : (nativeWordLines% actualRRPrime) C) :
    (nativeWordRestriction% actualRRNativeDivisorRestrictionDegree) C hregular hdim
      (finitePrime ((nativeWordLines% actualRRPrime) C) (InfinitePlace K) q) p hp =
    actualRRNativePrimeRestrictionDegree C p hp hregular hdim q := by
  rw [actualRRNativeDivisorRestrictionDegree_word C p hp hregular hdim
    (finitePrime ((nativeWordLines% actualRRPrime) C) (InfinitePlace K) q)]
  simp [finitePrime, includeFinite, Finsupp.support_single_ne_zero,
    Finset.toList_singleton]

/-- The actual I04 vertical diagonal is precisely the p coefficient of this
same native degree word. No independently supplied self-intersection occurs. -/
theorem actualRRVerticalSelfRestrictionDegree_prime :
    actualRRVerticalSelfRestrictionDegree C hregular hdim p hp =
      (actualRRNativePrimeRestrictionDegree C p hp hregular hdim p : ℝ) *
        Real.log (Ideal.absNorm (v).asIdeal : ℝ) := by
  unfold actualRRVerticalSelfRestrictionDegree
  rw [actualRRNativeFinitePrimeRestrictionDegree C p hp hregular hdim p]

end SignedWord
end ArithCoh.Faltings.RiemannRochConstruction
