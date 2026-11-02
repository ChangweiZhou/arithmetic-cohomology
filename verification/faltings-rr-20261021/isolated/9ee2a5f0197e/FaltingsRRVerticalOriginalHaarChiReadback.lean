import FaltingsRRVerticalOwnCoordinateCovolume
import RequestProject.Faltings.OriginalInsertionHaarChiReadback
import FaltingsRRActualH0TorsionDirect
import FaltingsRRVerticalOwnCoordinateMap
import FaltingsRRVerticalH1CoherentImage
import FaltingsRRVerticalCoherentCovolumes
import FaltingsRRVerticalGenericOriginalIso
import FaltingsRRVerticalOriginalMixedImage
import RequestProject.Faltings.ActualArithmeticChiCochainHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RequestProject.FiniteHermitian.DeterminantMap

/-! SOURCE ONLY. Exact next original-carrier vertical chi application.
This file fixes the original maps/bases and the density subtraction. It does
not postulate a Jacobian, a determinant isometry, or the chi increment.
The rank proof needed to square the matrix is explicitly an unresolved
APPLICATION of the actual vertical complex isomorphism and point naturality,
not a new geometry or generic Haar theorem. The exact carrier application is registered for a bounded check; no final increment is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct BigOperators Matrix
local macro "verticalChiCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiMixed%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalActualMixedIndices
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiCoherent%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalCoherentCovolumes
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnGeneric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnMixed%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOriginalMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnMap%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateMap
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnH1%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalH1CoherentImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalOwnCov%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateCovolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiUnscaled%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "S" => directVerticalOriginalRow C hregular hdim x v hx N hN




local notation "J" q:arg => (verticalOwnCov% verticalOwnJ) C hregular hdim x v hx N hN q
local notation "Q" q:arg => (verticalChiIndex% verticalQ) C hregular hdim x v hx N hN q
local notation "VA" q:arg => (verticalChiUnscaled% originalChiPlainVolume) C N hN q
local notation "VB" q:arg => (verticalChiUnscaled% originalChiPlainVolume) C M hM q

/-- This is the original H0 torsion, proved trivial using the actual flat
arithmetic curve and line, not omitted from the definition of chi. -/
private theorem verticalActualH0TorsionOrder (L : C.X.Modules) (hL : LocallyRankOne L) :
    (verticalChiUnscaled% originalChiTorsionOrder) C L 0 = 1 := by
  have ht := Submodule.isTorsionFree_iff_torsion_eq_bot.mp
    (originalArithmeticH0_isTorsionFree_direct C L hL)
  change (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)) : ℝ) = 1
  rw [ht]
  simp only [Nat.card_unique, Nat.cast_one]

/-- Actual own-coordinate arithmetic readback. Both supported Q1 and both
H1 torsion groups entered the checked coherent identity. Jacobians are the
proved original cohomology matrices; they have NOT been cancelled by an
assumed isometry. -/
private theorem verticalOriginalReferenceHaarChi_readback :
    (verticalChiDensity% originalReferenceHaarChi) C M hM -
      (verticalChiDensity% originalReferenceHaarChi) C N hN =
      Real.log (Nat.card (Q 0) : ℝ) - Real.log (Nat.card (Q 1) : ℝ) -
        Real.log (J 0) + Real.log (J 1) := by
  have ha0 := (verticalChiUnscaled% originalChiPlainVolume_ne_zero) C N hN 0
  have ha1 := (verticalChiUnscaled% originalChiPlainVolume_ne_zero) C N hN 1
  have hb0 := (verticalChiUnscaled% originalChiPlainVolume_ne_zero) C M hM 0
  have hb1 := (verticalChiUnscaled% originalChiPlainVolume_ne_zero) C M hM 1
  have hj0 := (verticalOwnCov% verticalOwnJ_pos) C hregular hdim x v hx N hN 0
  have hj1 := (verticalOwnCov% verticalOwnJ_pos) C hregular hdim x v hx N hN 1
  have hc := verticalCoherentCovolumeLogIdentity C hregular hdim x v hx N hN
  rw [← (verticalOwnCov% verticalOwnImage_eq_coherent0),
    ← (verticalOwnCov% verticalOwnImage_eq_coherent1),
    (verticalOwnCov% verticalOwnImage_covolume),
    (verticalOwnCov% verticalOwnImage_covolume),
    (verticalChiCoherent% verticalCoherentUpper1_eq)] at hc
  change Real.log (J 0 * VA 0 / VB 0) - Real.log (J 1 * VA 1 / VB 1) +
    Real.log ((verticalChiUnscaled% originalChiTorsionOrder) C N 1) -
      Real.log ((verticalChiUnscaled% originalChiTorsionOrder) C M 1) = _ at hc
  rw [Real.log_div (mul_ne_zero hj0.ne' ha0) hb0,
    Real.log_div (mul_ne_zero hj1.ne' ha1) hb1,
    Real.log_mul hj0.ne' ha0, Real.log_mul hj1.ne' ha1] at hc
  have hr0 : originalHRRank C N 0 = originalHRRank C M 0 :=
    (verticalOwnGeneric% verticalOriginalGenericRank) C hregular hdim x v hx N hN 0
  have hr1 : originalHRRank C N 1 = originalHRRank C M 1 :=
    (verticalOwnGeneric% verticalOriginalGenericRank) C hregular hdim x v hx N hN 1
  rw [(verticalChiUnscaled% originalReferenceHaarChi_unscaled) C M hM,
    (verticalChiUnscaled% originalReferenceHaarChi_unscaled) C N hN,
    verticalActualH0TorsionOrder C M hM, verticalActualH0TorsionOrder C N hN,
    Real.log_one, ← hr0, ← hr1]
  linarith only [hc]

/-- The original lambda-induced Haar characteristic, retaining the exact
remaining archimedean determinant norm expression. This is not the final
vertical increment until that expression is cancelled geometrically. -/
private theorem verticalOriginalPointHaarChi_readback
    (νN : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
    (νM : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding M) → ℝ)
    (hνN : ∀ w t, t ≠ 0 → 0 < νN w t)
    (hνM : ∀ w t, t ≠ 0 → 0 < νM w t) :
    (verticalChiDensity% originalPointNormHaarChi) C M hM νM -
      (verticalChiDensity% originalPointNormHaarChi) C N hN νN =
      Real.log (Nat.card (Q 0) : ℝ) - Real.log (Nat.card (Q 1) : ℝ) -
        Real.log (J 0) + Real.log (J 1) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (Real.log (νM w ((verticalChiDensity% originalPointVolumeElement) C M hM w.embedding)) -
         Real.log (νN w ((verticalChiDensity% originalPointVolumeElement) C N hN w.embedding))) := by
  rw [(verticalChiDensity% originalPointNormHaarChi_density) C M hM νM hνM,
    (verticalChiDensity% originalPointNormHaarChi_density) C N hN νN hνN]
  have h := verticalOriginalReferenceHaarChi_readback C hregular hdim x v hx N hN
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [h]

#print axioms verticalActualH0TorsionOrder
#print axioms verticalOriginalReferenceHaarChi_readback
#print axioms verticalOriginalPointHaarChi_readback
end ArithCoh.Faltings.RiemannRochConstruction
