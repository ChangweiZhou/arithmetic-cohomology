import FaltingsRRActualFiniteSignedNorm
import FaltingsRRActualHorizontalExteriorSquare
import FaltingsRRActualRestrictionGreenFrame
import RequestProject.Faltings.OriginalInsertionHaarChiNormLineFinite
import RequestProject.Faltings.OriginalInsertionRowDeterminantCoordinates
import RequestProject.Faltings.OriginalInsertionWeightedDeterminant
import RequestProject.Faltings.OriginalHaarPointFrames
import Mathlib.Tactic.Linarith

import FaltingsRRActualHorizontalHeadRelativeChi
import FaltingsRRActualUnitInsertionAbsolute
import FaltingsRRActualHorizontalPowerHeadTransport
import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree
import FaltingsRRActualHorizontalHeadHaar

/-! SOURCE ONLY / UNCOMPILED. Independent unit determinant constant and
complete original horizontal insertion. The constant retains the absolute
ordered Green factor; it is not defined by chi or by the RR polynomial. -/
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

local macro "unitLogScalar%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalHeadRelativeChi
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRInsertionScalar_ne_zero)

/-- Literal application of the ORIGINAL unit frame's lattice change. -/
private theorem actualRRUnitCanonical_absNorm (E : RelEffCartierDivisor C.f) :
    (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
      (originalSupportedUnitDetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
    (∏ w : InfinitePlace K, ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖ ^ w.mult) *
      (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (originalSupportedUnitQDetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  have hf : (ActualRR.fractionalCoordinates (originalSupportedUnitDetData C E).lattice :
      FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (originalSupportedUnitBasisChangeScalar C E) *
        (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice :
          FractionalIdeal (𝓞 K)⁰ K) := by
    apply FractionalIdeal.coeToSubmodule_injective
    simp only [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
      ActualRR.fractionalCoordinates_submodule]
    exact originalSupportedUnitDetData_lattice C E
  have hp : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰
      (originalSupportedUnitBasisChangeScalar C E)) : ℝ) =
      ∏ w : InfinitePlace K, ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖ ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton, ← mixedEmbedding.norm_eq_norm, mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply, InfinitePlace.norm_embedding_eq]
  rw [hf, map_mul, Rat.cast_mul, hp]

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

/-- Independent actual determinant of H0(E,O_E), with the ORIGINAL unit
canonical frame metric. This is not a determinant norm inferred from chi. -/
def actualRRHorizontalUnitDeterminantLine
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) :
    ArithCoh.Faltings.Calculus.MetrizedFractionalLine K := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  exact
    { lattice := (ActualRR.fractionalCoordinates (originalSupportedUnitDetData C E).lattice :
        FractionalIdeal (𝓞 K)⁰ K)
      lattice_ne_zero := Units.ne_zero _
      logScale := fun w => Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding) }

/-- The actual finiteE constant, independently constructed from the unit
quotient determinant and the SAME ordered off-support Green factor. -/
def actualRRHorizontalConstant
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) : ℝ := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  exact (actualRRHorizontalUnitDeterminantLine C hregular hdim p hp).arakelovDegree -
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
      (actualRRUnitOrderedGreenFactor C w.embedding hSmooth (P w) (A w) (hConnected w)
        (primeHorizontalOrderedPoints C E w.embedding))

/-- Absolute unit chi, with its original torsions. No adjunction or residue
metric identity is assumed: those later identify this independent b_E. -/
def actualRRHorizontalUnitHaar_constant
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := (headLines% actualRRUnit_locallyRankOne) C
  let hAU := locallyRankOne_twistDown E.ι U E.cartier hU
  let ηAU := fun w : InfinitePlace K => actualRRHorizontalUnitLowerPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp
  let νAU := fun w => (ηAU w).val
  show (headHaar% originalPointNormHaarChi) C U hU ν0 -
      (headHaar% originalPointNormHaarChi) C (twistDown E.ι U) hAU νAU =
    actualRRHorizontalConstant C hregular hdim hSmooth P A hConnected p hp from by
    let S := fun w : InfinitePlace K => ‖w.embedding (originalInsertionGenericRowScalar C E U hU)‖
    let c := fun w : InfinitePlace K => ‖w.embedding (originalSupportedUnitBasisChangeScalar C E)‖
    let Q := fun w : InfinitePlace K => actualRRRestrictionUnitFrameNorm C E w.embedding
    let V := fun w : InfinitePlace K => actualRRUnitOrderedGreenFactor
      C w.embedding hSmooth (P w) (A w) (hConnected w) (primeHorizontalOrderedPoints C E w.embedding)
    let b := fun w : InfinitePlace K => ν0 w ((headHaar% originalPointVolumeElement) C U hU w.embedding)
    let a := fun w : InfinitePlace K => νAU w
      ((headHaar% originalPointVolumeElement) C (twistDown E.ι U) hAU w.embedding)
    have hS (w : InfinitePlace K) : S w ≠ 0 := norm_ne_zero_iff.mpr
      ((map_ne_zero w.embedding).mpr ((unitLogScalar%) C E U hU))
    have hc (w : InfinitePlace K) : c w ≠ 0 := norm_ne_zero_iff.mpr
      ((map_ne_zero w.embedding).mpr (originalSupportedUnitBasisChangeScalar_ne_zero C E))
    have hQ (w : InfinitePlace K) : Q w ≠ 0 := ne_of_gt (actualRRRestrictionUnitFrameNorm_pos C E w.embedding)
    have hV (w : InfinitePlace K) : V w ≠ 0 := ne_of_gt
      (actualRRUnitOrderedGreenFactor_pos C w.embedding hSmooth (P w) (A w) (hConnected w)
        (primeHorizontalOrderedPoints C E w.embedding)
        ((headOrdered% primeHorizontalOrderedPoints_nodup) C E w.embedding))
    have hb (w : InfinitePlace K) : b w ≠ 0 := ne_of_gt (hν0Pos w _
      ((headHaar% originalPointVolumeElement_ne_zero) C U hU w.embedding))
    have ha (w : InfinitePlace K) : a w ≠ 0 := ne_of_gt ((ηAU w).property.2 _
      ((headHaar% originalPointVolumeElement_ne_zero) C (twistDown E.ι U) hAU w.embedding))
    have hpoint (w : InfinitePlace K) :
        Real.log (S w) + Real.log (b w) - Real.log (a w) =
          Real.log (c w) + Real.log (Q w) + Real.log (V w) := by
      have h := actualRRUnitOriginalInsertion_absolute C w.embedding hSmooth
        (P w) (A w) (hConnected w) E (ν0 w) (hν0Hom w) (hν0Pos w)
      change S w * b w = a w * (c w * Q w) * V w at h
      have hl := congrArg Real.log h
      simp only [Real.log_mul, mul_ne_zero, hS w, hc w, hQ w, hV w, hb w, ha w,
        not_false_eq_true, and_self] at hl
      linarith only [hl]
    have hsum := Finset.sum_congr (s := Finset.univ) (t := Finset.univ) rfl
      (fun w _ => congrArg (fun x : ℝ => (w.mult : ℝ) * x) (hpoint w))
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    let IQ := (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice :
      FractionalIdeal (𝓞 K)⁰ K)
    have hIQ : (FractionalIdeal.absNorm IQ : ℝ) ≠ 0 := by
      exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero
        (ActualRR.fractionalCoordinates (originalSupportedUnitQDetData C E).lattice)))
    have hfinite := congrArg Real.log (actualRRUnitCanonical_absNorm C E)
    rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun w _ => pow_ne_zero _ (hc w))) hIQ,
      Real.log_prod (fun w _ => pow_ne_zero _ (hc w))] at hfinite
    simp only [Real.log_pow] at hfinite
    have hr := originalPointNormHaarChi_insertion_finite C E U hU νAU ν0
      (fun w => (ηAU w).property.2) hν0Pos
    rw [← originalInsertionGenericRowScalar_weightedNorm C E U hU,
      Real.log_prod (fun w _ => pow_ne_zero _ (hS w))] at hr
    simp only [Real.log_pow] at hr
    change _ = (actualRRHorizontalUnitDeterminantLine C hregular hdim p hp).arakelovDegree -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (V w)
    change _ = -Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
      (originalSupportedUnitDetData C E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (Q w)) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (V w)
    linarith only [hr, hsum, hfinite]

/-- Full original horizontal insertion on the actual signed-head packets. -/
def actualRRHorizontalHeadHaar_full_insertion
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :=
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  let ηA := fun w : InfinitePlace K => actualRRHorizontalHeadLowerPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
  let ηB := fun w : InfinitePlace K => actualRRHorizontalHeadUpperPacket
    C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
      (ν0 w) (hν0Hom w) (hν0Pos w) p hp positive d ps n
  show (headHaar% originalPointNormHaarChi) C N hN (fun w => (ηB w).val) -
    (headHaar% originalPointNormHaarChi) C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN) (fun w => (ηA w).val) =
    (actualRRHorizontalHeadRestrictionLine C hregular hdim hSmooth P A hConnected
      p hp positive d ps n).arakelovDegree +
      actualRRHorizontalConstant C hregular hdim hSmooth P A hConnected p hp from by
    have hrel := actualRRHorizontalHeadHaar_relative_restrictionDegree
      C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos p hp positive d ps n
    have hunit := actualRRHorizontalUnitHaar_constant
      C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos p hp
    dsimp only at hrel hunit
    linarith only [hrel, hunit]

/-- Single signed power successor, now with its independent b_E evaluated. -/
theorem actualRRHorizontalPowerTailChi_full_step
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
      p hp positive d ps (n+1) -
      actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        p hp positive d ps n =
    (if positive then (1 : ℝ) else -1) *
      ((actualRRHorizontalHeadRestrictionLine C hregular hdim hSmooth P A hConnected
        p hp positive d ps n).arakelovDegree +
        actualRRHorizontalConstant C hregular hdim hSmooth P A hConnected p hp) := by
  rw [actualRRHorizontalPowerTailChi_head,
    actualRRHorizontalHeadHaar_full_insertion]

/-- Telescope the SAME fixed signed power. No support reordering and no
independently supplied norm family or increment is used. -/
theorem actualRRHorizontalPowerTailChi_full_power
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
      p hp positive d ps n -
      actualRRHorizontalPowerTailChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        p hp positive d ps 0 =
    (if positive then (1 : ℝ) else -1) *
      ((∑ k ∈ Finset.range n, (actualRRHorizontalHeadRestrictionLine
          C hregular hdim hSmooth P A hConnected p hp positive d ps k).arakelovDegree) +
        (n : ℝ) * actualRRHorizontalConstant C hregular hdim hSmooth P A hConnected p hp) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := actualRRHorizontalPowerTailChi_full_step C hregular hdim hSmooth
        P A hConnected ν0 hν0Hom hν0Pos p hp positive d ps n
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith only [h, ih]
end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
