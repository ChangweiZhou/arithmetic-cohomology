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

/-- Generic determinant pullback of a norm along a module-sheaf iso. Keeping
this as one generic definition (all instances are variables) keeps the
concrete unfoldings below cheap for the kernel. -/
def actualRRDeterminantPull {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {A B : X.Modules} (s : A ≅ B) (μ : cohomologyLine φ B → ℝ) :
    cohomologyLine φ A → ℝ :=
  fun y => μ (determinantEquiv φ s y)

theorem actualRRDeterminantPull_apply {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {A B : X.Modules} (s : A ≅ B) (μ : cohomologyLine φ B → ℝ)
    (y : cohomologyLine φ A) :
    actualRRDeterminantPull φ s μ y = μ (determinantEquiv φ s y) := rfl

theorem actualRRDeterminantPull_smul {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {A B : X.Modules} (s : A ≅ B) (μ : cohomologyLine φ B → ℝ)
    (hμ : ∀ (c : ℂ) y, μ (c • y) = ‖c‖ * μ y) (c : ℂ) (y : cohomologyLine φ A) :
    actualRRDeterminantPull φ s μ (c • y) = ‖c‖ * actualRRDeterminantPull φ s μ y :=
  (congrArg μ (LinearEquiv.map_smul (determinantEquiv φ s) c y)).trans (hμ c _)

theorem actualRRDeterminantPull_pos {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {A B : X.Modules} (s : A ≅ B) (μ : cohomologyLine φ B → ℝ)
    (hμ : ∀ y, y ≠ 0 → 0 < μ y) (y : cohomologyLine φ A) (hy : y ≠ 0) :
    0 < actualRRDeterminantPull φ s μ y :=
  hμ _ ((LinearEquiv.map_ne_zero_iff (determinantEquiv φ s)).mpr hy)

/-- This function is the pullback of the given suffix packet along the
specific original signed-factor map; it is not an extra metric parameter. -/
def actualRRVerticalSignedStepNorm (positive : Bool) (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding
      (sheafTensor (if positive then Pₚ else Iₚ) N)) → ℝ :=
  actualRRDeterminantPull (baseHom (complexFibreMap C w.embedding))
    (actualRRVerticalSignedFactorTailIso C hregular hdim p hp w.embedding N hN positive) (ν w)

theorem actualRRVerticalSignedStepNorm_eq (positive : Bool) (w : InfinitePlace K) :
    actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w =
      actualRRDeterminantPull (baseHom (complexFibreMap C w.embedding))
        (actualRRVerticalSignedFactorTailIso C hregular hdim p hp w.embedding N hN positive)
        (ν w) := rfl

include hν in
theorem actualRRVerticalSignedStepNorm_hom (positive : Bool)
    (w : InfinitePlace K) (c : ℂ) x :
    actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w (c • x) =
      ‖c‖ * actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w x := by
  rw [actualRRVerticalSignedStepNorm_eq]
  exact actualRRDeterminantPull_smul _ _ (ν w) (hν w) c x

include hνpos in
theorem actualRRVerticalSignedStepNorm_pos (positive : Bool)
    (w : InfinitePlace K) x (hx0 : x ≠ 0) :
    0 < actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w x := by
  rw [actualRRVerticalSignedStepNorm_eq]
  exact actualRRDeterminantPull_pos _ _ (ν w) (hνpos w) x hx0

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

theorem actualRRDeterminantPull_trans {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {A B D : X.Modules} (e : A ≅ B) (f : B ≅ D) (g : A ≅ D)
    (hg : g = e ≪≫ f) (h0 : FiniteDimensional ℂ (HR φ A 0))
    (h1 : FiniteDimensional ℂ (HR φ A 1))
    (μ : cohomologyLine φ D → ℝ) (y : cohomologyLine φ A) :
    actualRRDeterminantPull φ f μ (determinantEquiv φ e y) = μ (determinantEquiv φ g y) := by
  subst hg
  rw [actualRRDeterminantPull_apply, fixedHeadDeterminantEquiv_trans, LinearEquiv.trans_apply]

/-- The determinant transport does not depend on the chosen `HasExt` proof. -/
theorem actualRRDeterminantEquiv_hasExt_apply {X : Scheme.{0}}
    [i₁ : HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (i₂ : HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}))
    (φ : ℂ →+* Γ(X, ⊤)) {A B : X.Modules} (s : A ≅ B)
    (μ : cohomologyLine φ B → ℝ) (y : cohomologyLine φ A) :
    μ (@determinantEquiv X i₁ φ A B s y) = μ (@determinantEquiv X i₂ φ A B s y) := by
  obtain rfl : i₂ = i₁ := Subsingleton.elim _ _
  rfl

/-- The positive signed tail is literally the fixed positive tensor unit map. -/
theorem actualRRVerticalSignedFactorTailIso_true (σ : K →+* ℂ) :
    actualRRVerticalSignedFactorTailIso C hregular hdim p hp σ N hN true =
      verticalFixedPositiveTensorComplexIso C hregular hdim p hp N hN σ := rfl

/-- The native positive twist, with its carrier written as the native line. -/
def actualRRVerticalNativeTwistIso : Native ≅ sheafTensor Pₚ N :=
  verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN

theorem actualRRVerticalNativePositive_factor (σ : K →+* ℂ) :
    verticalNativePositiveComplexIso C hregular hdim p hp N hN σ =
      (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
        (actualRRVerticalNativeTwistIso C hregular hdim p hp N hN) ≪≫
      actualRRVerticalSignedFactorTailIso C hregular hdim p hp σ N hN true := by
  rw [actualRRVerticalSignedFactorTailIso_true]
  exact verticalNativeFixed_unit_factorization C hregular hdim p hp N hN σ

set_option maxHeartbeats 1000000 in
/-- The positive step norm, pulled back along the native twist, is the
original transported Haar norm. -/
theorem actualRRVerticalPositive_normTransport (w : InfinitePlace K) x :
    actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν true w
      (determinantEquiv (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso
          (actualRRVerticalNativeTwistIso C hregular hdim p hp N hN)) x) =
      originalVerticalHaarTransportedNorm C hregular hdim p v hx N hN ν w x := by
  have hfin (q : ℕ) : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Native) q) :=
    complexFibre_line_cohomology_finite C w.embedding _
      (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) q
  rw [actualRRVerticalSignedStepNorm_eq]
  refine (actualRRDeterminantPull_trans _ _ _
    (verticalNativePositiveComplexIso C hregular hdim p hp N hN w.embedding)
    (actualRRVerticalNativePositive_factor C hregular hdim p hp N hN w.embedding)
    (hfin 0) (hfin 1) (ν w) x).trans ?_
  refine (actualRRDeterminantEquiv_hasExt_apply
    (instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRVerticalFixedHeadIncrementNative
      C w.embedding) _ _ (ν w) x).trans ?_
  rw [← verticalHeadHaarPointLambda_inverse_unit C hregular hdim p hp N hN w.embedding]
  rfl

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
  have hm := originalPointNormHaarChi_arithmeticIso C Native (sheafTensor Pₚ N) hNative
    (sheafTensor_locallyRankOne Pₚ N hPₚ hN)
    (actualRRVerticalNativeTwistIso C hregular hdim p hp N hN)
    (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν true)
    (actualRRVerticalSignedStepNorm_hom C hregular hdim p hp N hN ν hν true)
    (actualRRVerticalSignedStepNorm_pos C hregular hdim p hp N hN ν hνpos true)
  have hn : (fun w x => actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν true w
      (determinantEquiv (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso
          (actualRRVerticalNativeTwistIso C hregular hdim p hp N hN)) x)) =
      originalVerticalHaarTransportedNorm C hregular hdim p v hx N hN ν := by
    funext w x
    exact actualRRVerticalPositive_normTransport C hregular hdim p hp N hN ν w x
  have hm' := (congrArg (fun μ => (signedStepDensity% originalPointNormHaarChi) C Native hNative μ)
    hn).symm.trans hm
  have h := verticalNativePacket_increment C hregular hdim p hp N hN ν hν hνpos
  rw [actualRRNativeRestrictionDegree_iso C p hp Native (sheafTensor Pₚ N) hNative
    (sheafTensor_locallyRankOne Pₚ N hPₚ hN)
    (actualRRVerticalNativeTwistIso C hregular hdim p hp N hN)] at h
  exact (congrArg (fun t => t - (signedStepDensity% originalPointNormHaarChi) C N hN ν)
    hm'.symm).trans h

set_option maxHeartbeats 1000000 in
/-- The determinant pullback along the original positive/negative cancellation
is the positive step applied to the negative step. -/
theorem actualRRVerticalNegative_normTransport (w : InfinitePlace K) x :
    ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso
        (actualRRVerticalPositiveNegativeCancellation C hregular hdim p N hN)) x) =
      actualRRVerticalSignedStepNorm C hregular hdim p hp (sheafTensor Iₚ N)
        (sheafTensor_locallyRankOne Iₚ N hIₚ hN)
        (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν false) true w x := by
  have hQ := sheafTensor_locallyRankOne Pₚ (sheafTensor Iₚ N) hPₚ
    (sheafTensor_locallyRankOne Iₚ N hIₚ hN)
  have hfin (q : ℕ) : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj
        (sheafTensor Pₚ (sheafTensor Iₚ N))) q) :=
    complexFibre_line_cohomology_finite C w.embedding _
      (pullback_locallyRankOne (complexFibreι C w.embedding) _ hQ) q
  rw [actualRRVerticalSignedStepNorm_eq, actualRRDeterminantPull_apply,
    actualRRVerticalSignedStepNorm_eq]
  exact (actualRRDeterminantPull_trans _ _ _ _
    (actualRRVerticalPositiveNegativeCancellation_complex C hregular hdim p hp w.embedding N hN)
    (hfin 0) (hfin 1) (ν w) x).symm

set_option maxHeartbeats 1000000 in
include hν hνpos in
/-- The negative factor is the inverse of the SAME positive packet. Its norm
square is the proved original evaluation/cancellation square, not an input. -/
theorem actualRRVerticalNegativePacket_increment :
    (signedStepDensity% originalPointNormHaarChi) C (sheafTensor Iₚ N)
      (sheafTensor_locallyRankOne Iₚ N hIₚ hN)
      (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν false) -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν =
      -((actualRRNativeRestrictionDegree C p hp N hN : ℝ) + (χO : ℝ)) * logNv := by
  have hM := sheafTensor_locallyRankOne Iₚ N hIₚ hN
  have hμ := actualRRVerticalSignedStepNorm_hom C hregular hdim p hp N hN ν hν false
  have hμpos := actualRRVerticalSignedStepNorm_pos C hregular hdim p hp N hN ν hνpos false
  have hQ := sheafTensor_locallyRankOne Pₚ (sheafTensor Iₚ N) hPₚ hM
  have he := originalPointNormHaarChi_arithmeticIso C (sheafTensor Pₚ (sheafTensor Iₚ N)) N hQ hN
    (actualRRVerticalPositiveNegativeCancellation C hregular hdim p N hN) ν hν hνpos
  have hn : (fun w x => ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso
        (actualRRVerticalPositiveNegativeCancellation C hregular hdim p N hN)) x)) =
      actualRRVerticalSignedStepNorm C hregular hdim p hp (sheafTensor Iₚ N) hM
        (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν false) true := by
    funext w x
    exact actualRRVerticalNegative_normTransport C hregular hdim p hp N hN ν w x
  have he' := (congrArg (fun μ => (signedStepDensity% originalPointNormHaarChi) C
    (sheafTensor Pₚ (sheafTensor Iₚ N)) hQ μ) hn).symm.trans he
  have h := actualRRVerticalPositivePacket_increment C hregular hdim p hp (sheafTensor Iₚ N) hM
    (actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν false) hμ hμpos
  rw [actualRRNativeRestrictionDegree_iso C p hp (sheafTensor Pₚ (sheafTensor Iₚ N)) N hQ hN
    (actualRRVerticalPositiveNegativeCancellation C hregular hdim p N hN)] at h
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
      intro F hF
      refine (actualRRVerticalNegativePacket_increment C hregular hdim p hp N hN ν hν hνpos).trans ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
  | true =>
      intro F hF
      refine (actualRRVerticalPositivePacket_increment C hregular hdim p hp N hN ν hν hνpos).trans ?_
      rw [actualRRNativeRestrictionDegree_tensor C p hp Pₚ N hPₚ hN]
      simp only [↓reduceIte, Int.cast_add, actualRRNativePrimeRestrictionDegree]
      ring

end ArithCoh.Faltings.RiemannRochConstruction
