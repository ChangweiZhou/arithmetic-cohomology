import FaltingsRRActualFiniteSignedNorm
import FaltingsRRActualHorizontalExteriorSquare
import FaltingsRRActualRestrictionGreenFrame
import RequestProject.Faltings.OriginalInsertionHaarChiNormLineFinite
import RequestProject.Faltings.OriginalInsertionRowDeterminantCoordinates
import RequestProject.Faltings.OriginalInsertionWeightedDeterminant
import RequestProject.Faltings.OriginalHaarPointFrames
import Mathlib.Tactic.Linarith

import FaltingsRRActualHorizontalHeadScalarProduct
import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree
import FaltingsRRActualHorizontalHeadHaar

/-! SOURCE ONLY / UNCOMPILED. Original torsion-bearing relative chi is the
actual canonical restriction norm-line degree. No insertion isometry, row
scalar, determinant norm, or degree equality is a premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration ArithCoh.SerreLambda
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "headLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headFiniteReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (headLines% actualRRPrime) C
local notation "Tail[" d "," ps "]" =>
  (headLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "Pow[" p "," s "," n "]" =>
  (headLines% actualRRPrimePower) C hregular hdim p s n

local macro "logActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

private theorem actualRRInsertionScalar_ne_zero
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalInsertionGenericRowScalar C E N hN ≠ 0 := by
  letI := (logActual% actualMiddleQ_finite) C E N hN
  letI := (logActual% actualMiddleQ_projective) C E N hN
  rw [← originalInsertionGenericRowScalar_detCoordinates C E N hN]
  exact div_ne_zero (mul_ne_zero (determinantScalar_ne_zero _ _ _)
    (determinantScalar_ne_zero _ _ _)) (determinantScalar_ne_zero _ _ _)

section Pointwise
variable (σ : K →+* ℂ)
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
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (ν0 : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ (c : ℂ) x, ν0 (c • x) = ‖c‖ * ν0 x)
  (hν0Pos : ∀ x, x ≠ 0 → 0 < ν0 x)

/-- The actual pointwise logarithm of the proved original scalar product. -/
def actualRRHorizontalHeadLogRatio
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := (headLines% actualRRUnit_locallyRankOne) C
  let hAN := locallyRankOne_twistDown E.ι N E.cartier hN
  let hAU := locallyRankOne_twistDown E.ι U E.cartier hU
  let ηA := actualRRHorizontalHeadLowerPacket C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n
  let ηB := actualRRHorizontalHeadUpperPacket C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n
  let ηAU := actualRRHorizontalUnitLowerPacket C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp
  let SN := ‖σ (originalInsertionGenericRowScalar C E N hN)‖
  let SU := ‖σ (originalInsertionGenericRowScalar C E U hU)‖
  let cN := ‖σ (originalSupportedBasisChangeScalar C E N hN)‖
  let cU := ‖σ (originalSupportedUnitBasisChangeScalar C E)‖
  let QN := actualRRHorizontalHeadRestrictionFrameNorm C hregular hdim σ hSmooth P A hConnected
    p hp positive d ps n
  let QU := actualRRRestrictionUnitFrameNorm C E σ
  let b := ηB.val ((headHaar% originalPointVolumeElement) C N hN σ)
  let a := ηA.val ((headHaar% originalPointVolumeElement) C (twistDown E.ι N) hAN σ)
  let u := ν0 ((headHaar% originalPointVolumeElement) C U hU σ)
  let au := ηAU.val ((headHaar% originalPointVolumeElement) C (twistDown E.ι U) hAU σ)
  show (Real.log cN - Real.log cU) - Real.log SN + Real.log SU -
      (Real.log b - Real.log a) + (Real.log u - Real.log au) =
      -(Real.log QN - Real.log QU) from by
    have hSN : SN ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr
      (actualRRInsertionScalar_ne_zero C E N hN))
    have hSU : SU ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr
      (actualRRInsertionScalar_ne_zero C E U hU))
    have hcN : cN ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr
      (originalSupportedBasisChangeScalar_ne_zero C E N hN))
    have hcU : cU ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr
      (originalSupportedUnitBasisChangeScalar_ne_zero C E))
    have hQN : QN ≠ 0 := ne_of_gt (actualRRHorizontalHeadRestrictionFrameNorm_pos
      C hregular hdim σ hSmooth P A hConnected p hp positive d ps n)
    have hQU : QU ≠ 0 := ne_of_gt (actualRRRestrictionUnitFrameNorm_pos C E σ)
    have hb : b ≠ 0 := ne_of_gt (ηB.property.2 _
      ((headHaar% originalPointVolumeElement_ne_zero) C N hN σ))
    have ha : a ≠ 0 := ne_of_gt (ηA.property.2 _
      ((headHaar% originalPointVolumeElement_ne_zero) C (twistDown E.ι N) hAN σ))
    have hu : u ≠ 0 := ne_of_gt (hν0Pos _
      ((headHaar% originalPointVolumeElement_ne_zero) C U hU σ))
    have hau : au ≠ 0 := ne_of_gt (ηAU.property.2 _
      ((headHaar% originalPointVolumeElement_ne_zero) C (twistDown E.ι U) hAU σ))
    have hs := actualRRHorizontalHeadScalarProduct_proof C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp positive d ps n
    change SN * b * au * cU * QU = SU * u * a * cN * QN at hs
    have hl := congrArg Real.log hs
    simp only [Real.log_mul, mul_ne_zero, hSN, hSU, hcN, hcU, hQN, hQU, hb, ha, hu, hau,
      not_false_eq_true, and_self] at hl
    linarith only [hl]
end Pointwise

section AllPlaces
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding
    (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

/-- Existing norm-line construction on the exact intermediate head carrier.
The lattice and both canonical determinant frame norms are computed, not inputs. -/
def actualRRHorizontalHeadRestrictionLine
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    ArithCoh.Faltings.Calculus.MetrizedFractionalLine K := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  exact
    { lattice := (ActualRR.fractionalCoordinates
        (originalSupportedNormLineCanonicalLattice C E N hN) : FractionalIdeal (𝓞 K)⁰ K)
      lattice_ne_zero := Units.ne_zero _
      logScale := fun w => Real.log (actualRRHorizontalHeadRestrictionFrameNorm
        C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p hp positive d ps n) -
          Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding) }

/-- FULL relative original chi calculation. Both cohomological torsions are
retained by the original arithmetic readback. The archimedean cancellation is
the proved same-map scalar product, and the result is the actual canonical
restriction norm-line degree, not an assumed degree/intersection equation. -/
def actualRRHorizontalHeadHaar_relative_restrictionDegree
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := (headLines% actualRRUnit_locallyRankOne) C
  let hAN := locallyRankOne_twistDown E.ι N E.cartier hN
  let hAU := locallyRankOne_twistDown E.ι U E.cartier hU
  let ηA := fun w : InfinitePlace K => actualRRHorizontalHeadLowerPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
  let ηB := fun w : InfinitePlace K => actualRRHorizontalHeadUpperPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
  let ηAU := fun w : InfinitePlace K => actualRRHorizontalUnitLowerPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp
  let νA := fun w => (ηA w).val
  let νB := fun w => (ηB w).val
  let νAU := fun w => (ηAU w).val
  show
    ((headHaar% originalPointNormHaarChi) C N hN νB -
      (headHaar% originalPointNormHaarChi) C (twistDown E.ι N) hAN νA) -
    ((headHaar% originalPointNormHaarChi) C U hU ν0 -
      (headHaar% originalPointNormHaarChi) C (twistDown E.ι U) hAU νAU) =
    (actualRRHorizontalHeadRestrictionLine C hregular hdim hSmooth P A hConnected
      p hp positive d ps n).arakelovDegree from by
    have hr := actualRRHorizontalHeadHaar_relative_readback C hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp positive d ps n
    have hnN (w : InfinitePlace K) : ‖w.embedding (originalInsertionGenericRowScalar C E N hN)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr (actualRRInsertionScalar_ne_zero C E N hN))
    have hnU (w : InfinitePlace K) : ‖w.embedding (originalInsertionGenericRowScalar C E U hU)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr (actualRRInsertionScalar_ne_zero C E U hU))
    have hcN (w : InfinitePlace K) : ‖w.embedding (originalSupportedBasisChangeScalar C E N hN)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr (originalSupportedBasisChangeScalar_ne_zero C E N hN))
    have hcU (w : InfinitePlace K) : ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr (originalSupportedUnitBasisChangeScalar_ne_zero C E))
    have hc (w : InfinitePlace K) : w (originalSupportedNormLineBasisChangeScalar C E N hN) =
        ‖w.embedding (originalSupportedBasisChangeScalar C E N hN)‖ /
          ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖ := by
      rw [← InfinitePlace.norm_embedding_eq, originalSupportedNormLineBasisChangeScalar,
        map_div₀, norm_div]
    have hc0 (w : InfinitePlace K) : w (originalSupportedNormLineBasisChangeScalar C E N hN) ≠ 0 := by
      rw [hc]
      exact div_ne_zero (hcN w) (hcU w)
    have hs := Finset.sum_congr (s := Finset.univ) (t := Finset.univ) rfl
      (fun w _ => congrArg (fun x : ℝ => (w.mult : ℝ) * x)
        (actualRRHorizontalHeadLogRatio C hregular hdim w.embedding hSmooth (P w) (A w)
          (hConnected w) (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n))
    dsimp only at hr hs
    rw [Real.log_prod (fun w _ => pow_ne_zero _ (hc0 w)),
      Real.log_prod (fun w _ => pow_ne_zero _ (hnN w)),
      Real.log_prod (fun w _ => pow_ne_zero _ (hnU w))] at hr
    simp only [Real.log_pow, hc, Real.log_div (hcN _) (hcU _)] at hr
    simp only [mul_add, mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] at hs
    change _ = -Real.log (FractionalIdeal.absNorm
      (ActualRR.fractionalCoordinates (originalSupportedNormLineCanonicalLattice C E N hN) :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (Real.log (actualRRHorizontalHeadRestrictionFrameNorm C hregular hdim w.embedding
          hSmooth (P w) (A w) (hConnected w) p hp positive d ps n) -
            Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding))
    linarith only [hr, hs]
end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
