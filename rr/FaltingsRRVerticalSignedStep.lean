import FaltingsRRVerticalHeadCoherence
import FaltingsRRVerticalNativeDegreeWord
import FaltingsRRVerticalCanonicalPresentationDegree

/-! SOURCE ONLY / UNCOMPILED. The original vertical Haar application is
parametrized by one already constructed suffix packet, so that the exact
finite06 signed-power recursion can consume it. The endpoint does not take
an independently supplied norm family, recurrence, or canonical degree. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
local macro "signedStepLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (signedStepLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
  (hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x)
  (hνpos : ∀ w x, x ≠ 0 → 0 < ν w x)
local notation "Pₚ" => (signedStepLines% actualRRPrimePositive) C hregular hdim p
local notation "Iₚ" => (signedStepLines% actualRRPrimeNegative) C p
local notation "hPₚ" => (signedStepLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "hIₚ" => (signedStepLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "v" => (signedStepLines% actualRRVerticalPlace) C p hp
local notation "hx" => (signedStepLines% actualRRVerticalPlace_image) C p hp
local notation "V" => originalVerticalComponentScheme C p v hx
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension C p v hx
  (SheafOfModules.unit (V).ringCatSheaf) (originalUnit_locallyRankOne _)
local notation "logNv" => Real.log (Ideal.absNorm (v).asIdeal : ℝ)
local notation "Native" => originalRegularModel_verticalPositiveTwist C hregular hdim p v hx N hN
local notation "hNative" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx N hN

/-- This function is the pullback of the given suffix packet along the
specific original signed-factor map; it is not an extra metric parameter. -/
def actualRRVerticalSignedStepNorm (positive : Bool) (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding
      (sheafTensor (if positive then Pₚ else Iₚ) N)) → ℝ :=
  fun x => ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (actualRRVerticalSignedFactorTailIso C hregular hdim p hp w.embedding N hN positive) x)

include hν in
theorem actualRRVerticalSignedStepNorm_hom (positive : Bool)
    (w : InfinitePlace K) (c : ℂ) x :
    actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w (c • x) =
      ‖c‖ * actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w x := by
  dsimp only [actualRRVerticalSignedStepNorm]
  rw [LinearEquiv.map_smul, hν]

include hνpos in
theorem actualRRVerticalSignedStepNorm_pos (positive : Bool)
    (w : InfinitePlace K) x (hx0 : x ≠ 0) :
    0 < actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w x :=
  hνpos w _ ((LinearEquiv.map_ne_zero_iff _).mpr hx0)

include hν hνpos in
/-- Same actual native-row finite/cardinal/Euler application as the original
fixed-tail theorem, with the suffix packet abstracted only for recursion. -/
private theorem verticalNativePacket_increment :
    (signedStepDensity% originalPointNormHaarChi) C Native hNative
      (originalVerticalHaarTransportedNorm C hregular hdim p v hx N hN ν) -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν =
      ((actualRRNativeRestrictionDegree C p hp Native hNative : ℝ) + (χO : ℝ)) * logNv := by
  have hchi := originalVerticalHaarChi_transported C hregular hdim p v hx N hN ν hν hνpos
  let i := originalVerticalComponentImmersion C p v hx
  let L := (Scheme.Modules.pullback i).obj Native
  let hL := pullback_locallyRankOne i Native hNative
  let piV := originalVerticalComponentToResidueField C p v hx
  have hcard (q : ℕ) :
      Nat.card ((signedStepIndex% verticalQ) C hregular hdim p v hx N hN q) =
        Nat.card (HR (baseHom piV) L q) := by
    letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C p v hx
    exact Nat.card_congr
      (ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv i L q C.f).toEquiv
  rw [hcard 0, hcard 1] at hchi
  have hlog := originalVerticalComponent_anyLine_logEuler_absNorm C p v hx L hL
  have hd := (signedStepDegree% actualRRNativeLineDegree_euler) C p hp L hL
  have hdR : (originalVerticalComponent_anyLine_eulerDimension C p v hx L hL : ℝ) =
      (actualRRNativeRestrictionDegree C p hp Native hNative : ℝ) + (χO : ℝ) := by
    exact_mod_cast (sub_eq_iff_eq_add.mp hd)
  have hlog' : Real.log (Nat.card (HR (baseHom piV) L 0) : ℝ) -
      Real.log (Nat.card (HR (baseHom piV) L 1) : ℝ) =
      (originalVerticalComponent_anyLine_eulerDimension C p v hx L hL : ℝ) * logNv := by
    simpa only [originalVerticalComponent_anyLine_eulerDimension, Int.cast_sub,
      Int.cast_natCast] using hlog
  exact hchi.trans (hlog'.trans (congrArg (fun t : ℝ => t * logNv) hdR))

include hν hνpos in
/-- Positive one-factor Haar increment on the exact fixed arithmetic tensor
carrier, with independent native degree of that same upper line. -/
theorem actualRRVerticalPositivePacket_increment :
    (signedStepDensity% originalPointNormHaarChi) C (sheafTensor Pₚ N)
      (sheafTensor_locallyRankOne Pₚ N hPₚ hN)
      (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν true) -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν =
      ((actualRRNativeRestrictionDegree C p hp (sheafTensor Pₚ N)
        (sheafTensor_locallyRankOne Pₚ N hPₚ hN) : ℝ) + (χO : ℝ)) * logNv := by
  let M := sheafTensor Pₚ N
  let hM := sheafTensor_locallyRankOne Pₚ N hPₚ hN
  let J := verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN
  let μ := actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν true
  have hm := originalPointNormHaarChi_arithmeticIso C Native M hNative hM J μ
    (actualRRVerticalSignedStepNorm_hom C hregular hdim p hp N hN ν hν true)
    (actualRRVerticalSignedStepNorm_pos C hregular hdim p hp N hN ν hνpos true)
  have hn : (fun w x => μ w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J) x)) =
      originalVerticalHaarTransportedNorm C hregular hdim p v hx N hN ν := by
    funext w x
    change ν w ((determinantEquiv _
      (verticalFixedPositiveTensorComplexIso C hregular hdim p hp N hN w.embedding))
        (determinantEquiv _ ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J) x)) = _
    rw [← LinearEquiv.trans_apply, ← fixedHeadDeterminantEquiv_trans]
    change ν w (determinantEquiv _
      (verticalNativePositiveComplexIso C hregular hdim p hp N hN w.embedding) x) = _
    rw [← verticalHeadHaarPointLambda_inverse_unit C hregular hdim p hp N hN w.embedding]
    rfl
  rw [hn] at hm
  rw [← hm]
  have h := verticalNativePacket_increment C hregular hdim p hp N hN ν hν hνpos
  rw [actualRRNativeRestrictionDegree_iso C p hp Native M hNative hM J] at h
  exact h

include hν hνpos in
/-- The negative factor is the inverse of the SAME positive packet. Its norm
square is the proved original evaluation/cancellation square, not an input. -/
theorem actualRRVerticalNegativePacket_increment :
    (signedStepDensity% originalPointNormHaarChi) C (sheafTensor Iₚ N)
      (sheafTensor_locallyRankOne Iₚ N hIₚ hN)
      (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν false) -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν =
      -((actualRRNativeRestrictionDegree C p hp N hN : ℝ) + (χO : ℝ)) * logNv := by
  let M := sheafTensor Iₚ N
  let hM := sheafTensor_locallyRankOne Iₚ N hIₚ hN
  let μ := actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν false
  have hμ := actualRRVerticalSignedStepNorm_hom C hregular hdim p hp N hN ν hν false
  have hμpos := actualRRVerticalSignedStepNorm_pos C hregular hdim p hp N hN ν hνpos false
  let Q := sheafTensor Pₚ M
  let hQ := sheafTensor_locallyRankOne Pₚ M hPₚ hM
  let E := actualRRVerticalPositiveNegativeCancellation C hregular hdim p N hN
  have he := originalPointNormHaarChi_arithmeticIso C Q N hQ hN E ν hν hνpos
  have hn : (fun w x => ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso E) x)) =
      actualRRVerticalSignedStepNorm C hregular hdim p hp M hM μ true := by
    funext w x
    rw [actualRRVerticalPositiveNegativeCancellation_complex C hregular hdim p hp w.embedding N hN,
      fixedHeadDeterminantEquiv_trans]
    rfl
  rw [hn] at he
  have h := actualRRVerticalPositivePacket_increment C hregular hdim p hp M hM μ hμ hμpos
  rw [he, actualRRNativeRestrictionDegree_iso C p hp Q N hQ hN E] at h
  linarith

include hν hνpos in
/-- Both signs in the same scalar polynomial, for induction on the fixed
natural power. The sign is literal Bool, not a recurrence assumption. -/
theorem actualRRVerticalSignedPacket_increment (positive : Bool) :
    let F := if positive then Pₚ else Iₚ
    let hF : LocallyRankOne F := by
      cases positive
      · exact hIₚ
      · exact hPₚ
    (signedStepDensity% originalPointNormHaarChi) C (sheafTensor F N)
      (sheafTensor_locallyRankOne F N hF hN)
      (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive) -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν =
      ((if positive then (1:ℝ) else -1) *
        ((actualRRNativeRestrictionDegree C p hp N hN : ℝ) + (χO : ℝ)) +
        (if positive then (actualRRNativePrimeRestrictionDegree C p hp hregular hdim p : ℝ)
          else 0)) * logNv := by
  cases positive with
  | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, add_zero] using
        actualRRVerticalNegativePacket_increment C hregular hdim p hp N hN ν hν hνpos
  | true =>
      have h := actualRRVerticalPositivePacket_increment C hregular hdim p hp N hN ν hν hνpos
      rw [actualRRNativeRestrictionDegree_tensor] at h
      simpa only [↓reduceIte, one_mul, Int.cast_add, add_assoc, add_left_comm, add_comm]
        using h

end ArithCoh.Faltings.RiemannRochConstruction
