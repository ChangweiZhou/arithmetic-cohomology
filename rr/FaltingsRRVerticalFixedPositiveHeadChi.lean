import FaltingsRRVerticalFixedPositiveHead
import FaltingsRRActualHaarChiIsoTransport

/-! SOURCE ONLY / UNCOMPILED. The native χ increment read on the fixed
positive tensor carrier. Split off from `FaltingsRRVerticalFixedPositiveHead`;
no module imports it. Elaboration of the comparison between the fixed and
native head norms is still too slow (definitional unfolding of the
determinant-line carriers), so this file is not yet built. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.FiniteHermitian
open scoped TensorProduct Classical
local macro "fixedHeadLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadPacket%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFixedHeadIncrement
    `ArithCoh.Faltings.RiemannRochConstruction.verticalHeadTailPacket)
local macro "fixedHeadTailNorm%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFixedHeadIncrement
    `ArithCoh.Faltings.RiemannRochConstruction.verticalHeadTailNorm)
local macro "fixedHeadDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section FixedTail
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Prime" => (fixedHeadLines% actualRRPrime) C
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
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
  (d : (fixedHeadLines% actualRRPrime) C →₀ ℤ) (ps : List ((fixedHeadLines% actualRRPrime) C))
  (p : (fixedHeadLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "Tail" => (fixedHeadLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "hTail" => (fixedHeadLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
local notation "Pₚ" => (fixedHeadLines% actualRRPrimePositive) C hregular hdim p
local notation "hPₚ" => (fixedHeadLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "Fixed" => sheafTensor (Pₚ) Tail
local notation "hFixed" => sheafTensor_locallyRankOne (Pₚ) Tail (hPₚ) hTail
local notation "v" => (fixedHeadLines% actualRRVerticalPlace) C p hp
local notation "hx" => (fixedHeadLines% actualRRVerticalPlace_image) C p hp
local notation "Native" => originalRegularModel_verticalPositiveTwist C hregular hdim p v hx Tail hTail
local notation "hNative" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx Tail hTail
local notation "η" w:arg => fixedHeadPacket% C hregular hdim hSmooth P A hConnected
  ν0 hν0Hom hν0Pos d ps w
local notation "νTail" => (fixedHeadTailNorm%) C hregular hdim hSmooth P A hConnected
  ν0 hν0Hom hν0Pos d ps
local instance (w : InfinitePlace K) (q : ℕ) :
    FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding Native) q) :=
  complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
    (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) q
local instance (w : InfinitePlace K) (q : ℕ) :
    FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding Fixed) q) :=
  complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Fixed)
    (pullback_locallyRankOne (complexFibreι C w.embedding) Fixed hFixed) q
local instance (w : InfinitePlace K) (q : ℕ) :
    FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Native) q) :=
  complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
    (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) q

/-- The native-to-fixed twist with its carriers named as the native and
fixed lines. -/
def actualRRVerticalNativeFixedTwist : Native ≅ Fixed :=
  verticalNativeFixedPositiveTwistIso C hregular hdim p hp Tail hTail
local notation "J" => actualRRVerticalNativeFixedTwist C hregular hdim d ps p hp

/-- The determinant transport along the fixed tensor unit pullback. -/
def actualRRVerticalFixedPositiveHeadTransport (w : InfinitePlace K)
    (x : pointLambda C w.embedding (complexLine C w.embedding Fixed)) :
    pointLambda C w.embedding (complexLine C w.embedding Tail) :=
  determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (verticalFixedPositiveTensorComplexIso C hregular hdim p hp Tail hTail w.embedding) x

/-- No independently assigned upper norm: it is the literal fixed tensor unit
pullback of the already constructed same-word suffix norm. -/
def actualRRVerticalFixedPositiveHeadNorm (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding Fixed) → ℝ :=
  fun x => νTail w (actualRRVerticalFixedPositiveHeadTransport C hregular hdim d ps p hp w x)

/-- The determinant transport along the native-to-fixed twist. -/
abbrev actualRRVerticalNativeToFixedTransport (w : InfinitePlace K)
    (x : pointLambda C w.embedding (complexLine C w.embedding Native)) :
    pointLambda C w.embedding (complexLine C w.embedding Fixed) :=
  determinantEquiv (baseHom (complexFibreMap C w.embedding))
    ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J) x

private theorem actualRRVerticalFixedPositiveHeadNorm_native :
    (fun (w : InfinitePlace K) x =>
      actualRRVerticalFixedPositiveHeadNorm C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos d ps p hp w
        (actualRRVerticalNativeToFixedTransport C hregular hdim d ps p hp w x)) =
      actualRRVerticalNativeHeadNorm C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos d ps p hp := by
  funext w x
  show νTail w (actualRRVerticalFixedPositiveHeadTransport C hregular hdim d ps p hp w
      (actualRRVerticalNativeToFixedTransport C hregular hdim d ps p hp w x)) =
    νTail w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      (verticalNativePositiveComplexIso C hregular hdim p hp Tail hTail w.embedding) x)
  rw [verticalNativeFixed_unit_factorization]
  haveI (q : ℕ) : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj
        (originalRegularModel_verticalCommonFrames C hregular hdim p v hx Tail hTail).invGF) q) :=
    complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
      (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) q
  rw [fixedHeadDeterminantEquiv_trans, LinearEquiv.trans_apply]
  dsimp only [actualRRVerticalFixedPositiveHeadTransport, actualRRVerticalNativeToFixedTransport,
    actualRRVerticalNativeFixedTwist]

/-- The accepted native χ increment now on the specific fixed positive
arithmetic tensor carrier. Its restriction degree remains the independently
constructed native degree of that same upper line. -/
theorem actualRRVerticalFixedPositiveHeadHaarChi_increment :
    (fixedHeadDensity% originalPointNormHaarChi) C Fixed hFixed
        (actualRRVerticalFixedPositiveHeadNorm C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos d ps p hp) -
      (fixedHeadDensity% originalPointNormHaarChi) C Tail hTail νTail =
      (((fixedHeadDegree% actualRRNativeLineDegree) C p hp
          ((Scheme.Modules.pullback (originalVerticalComponentImmersion C p v hx)).obj Native)
          (pullback_locallyRankOne (originalVerticalComponentImmersion C p v hx)
            Native hNative) : ℝ) +
        (originalVerticalComponent_anyLine_eulerDimension C p v hx
          (SheafOfModules.unit (originalVerticalComponentScheme C p v hx).ringCatSheaf)
          (originalUnit_locallyRankOne _) : ℝ)) *
        Real.log (Ideal.absNorm (v).asIdeal : ℝ) := by
  let ν := actualRRVerticalFixedPositiveHeadNorm C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos d ps p hp
  have hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x := by
    intro w c x
    simp only [ν, actualRRVerticalFixedPositiveHeadNorm,
      actualRRVerticalFixedPositiveHeadTransport, map_smul]
    exact (η w).property.1 c _
  have hνpos : ∀ w x, x ≠ 0 → 0 < ν w x := by
    intro w x hx0
    simp only [ν, actualRRVerticalFixedPositiveHeadNorm,
      actualRRVerticalFixedPositiveHeadTransport]
    exact (η w).property.2 _ ((LinearEquiv.map_ne_zero_iff _).mpr hx0)
  have h := originalPointNormHaarChi_arithmeticIso C Native Fixed hNative hFixed J ν hν hνpos
  rw [← h]
  rw [actualRRVerticalFixedPositiveHeadNorm_native]
  exact actualRRVerticalNativeHeadHaarChi_increment C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos d ps p hp

end FixedTail
end ArithCoh.Faltings.RiemannRochConstruction
