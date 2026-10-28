import FaltingsRRHorizontalCanonicalRestrictionIntersection
import FaltingsRRHorizontalHeadInsertionDirect
import FaltingsRRActualTerminalFold

/-! SOURCE-ONLY WHOLE HORIZONTAL CONSUMER / UNCOMPILED.
The original finite06 packets, arithmetic Haar chi, signed integer head,
actual restriction degree and independent b_E are composed without a new
norm family or a supplied increment/isometry premise. All geometric leaves
are named actual producers; upstream tensor and canonical residue metric
sources must be completed and then the whole chain validated. This file is
not an acceptance claim for those dependencies or the complete RR theorem. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical BigOperators
local macro "horizontalQuadraticLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "horizontalQuadraticNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "horizontalQuadraticTerminal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualTerminalFold
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Prime" => (horizontalQuadraticLines% actualRRPrime) C₀
local notation "Divisor" => (horizontalQuadraticLines% actualRRDivisor) C₀
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
local notation "I" => actualRRIntersection C₀ hregular hdim hSmooth P A hConnected
local notation "κ" => actualRRPrimeIntersectionKernel C₀ hregular hdim hSmooth P A hConnected

private theorem horizontalSingle_pair_single (p q : Prime) (z t : ℤ) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z))
      (includeFinite Prime (InfinitePlace K) (Finsupp.single q t)) =
      (z : ℝ) * (t : ℝ) * κ p q := by
  rw [actualRRSinglePrime_pair C hregular hdim hSmooth P A hConnected]
  simp only [includeFinite, Prod.fst, Prod.snd, Finsupp.sum_single_index,
    Int.cast_zero, zero_mul, archFibreMass, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  ring

private theorem horizontalSingle_pair_word (p : Prime) (z : ℤ)
    (d : Prime →₀ ℤ) (ps : List Prime) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z))
      (actualRRFixedWordDivisor C d ps) =
      (z : ℝ) * (ps.map (fun q => (d q : ℝ) * κ p q)).sum := by
  induction ps with
  | nil => simp [actualRRFixedWordDivisor, includeFinite, (I).zero_right]
  | cons q qs ih =>
      rw [(horizontalQuadraticTerminal% actualRRFixedWordDivisor_cons) C d q qs,
        (I).add_right, ih, horizontalSingle_pair_single]
      simp only [List.map_cons, List.sum_cons]
      ring

private theorem horizontalSingle_pair_multiple (p : Prime) (z : ℤ) (D : Divisor) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z)) D =
      (z : ℝ) * (I).pair (finitePrime Prime (InfinitePlace K) p) D := by
  rw [actualRRSinglePrime_pair C hregular hdim hSmooth P A hConnected p z D]
  change _ = (z : ℝ) * (I).pair
    (includeFinite Prime (InfinitePlace K) (Finsupp.single p 1)) D
  rw [actualRRSinglePrime_pair C hregular hdim hSmooth P A hConnected p 1 D]
  simp only [Int.cast_one, one_mul]

variable
  (ν0 : ∀ w : InfinitePlace K, pointLambda (C.toProjectiveFlatRelativeCurve) w.embedding (complexLine (C.toProjectiveFlatRelativeCurve) w.embedding
    (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : ((horizontalQuadraticLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (horizontalQuadraticLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (d : ((horizontalQuadraticLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) →₀ ℤ) (ps : List ((horizontalQuadraticLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))) (p : ((horizontalQuadraticLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))) (hp : (C.f p.1).asIdeal = ⊥)
local notation "tailK" => (ps.map (fun q => (d q : ℝ) * κ p q)).sum
local notation "omegaK" => (I).pair (finitePrime Prime (InfinitePlace K) p) omega_rel
local notation "bE" => actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp
local notation "χP" s:arg n:arg => actualRRHorizontalPowerTailChi C₀ hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos p hp s d ps n
local notation "χWord" qs:arg => actualRRFixedWordChi C hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos d qs
local notation "χ" => actualRRGreenHaarChi C₀ hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos

include eOmega hcanonical in
/-- Same signed-power telescope, now with actual restriction and genuine
canonical b_E values. Both signs use the unchanged original power packets. -/
private theorem horizontalPower_quadratic (positive : Bool) (n : ℕ) :
    χP positive n - χP positive 0 =
      (if positive then (n : ℝ) else -(n : ℝ)) * tailK +
        (n : ℝ)^2 / 2 * κ p p -
        (if positive then (n : ℝ) else -(n : ℝ)) / 2 * omegaK := by
  have hb := actualRRHorizontalConstant_canonical_intersection C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical p hp
  rw [(I).add_right] at hb
  have hself : (I).pair (finitePrime Prime (InfinitePlace K) p)
      (finitePrime Prime (InfinitePlace K) p) = κ p p := by
    simpa only [finitePrime, Int.cast_one, one_mul] using
      horizontalSingle_pair_single C hregular hdim hSmooth P A hConnected p p 1 1
  rw [hself] at hb
  cases positive with
  | false =>
      change χP false n - χP false 0 = -(n : ℝ) * tailK +
        (n : ℝ)^2 / 2 * κ p p - (-(n : ℝ)) / 2 * omegaK
      induction n with
      | zero => simp
      | succ n ih =>
          have hs := actualRRHorizontalPowerTailChi_full_step C₀ hregular hdim hSmooth
            P A hConnected ν0 hν0Hom hν0Pos p hp false d ps n
          rw [actualRRHorizontalHeadRestrictionLine_degree] at hs
          change χP false (n+1) - χP false n =
            (-1 : ℝ) * (tailK + (-(n : ℝ)) * κ p p + bE) at hs
          rw [neg_one_mul] at hs
          push_cast
          nlinarith only [hs, ih, hb]
  | true =>
      change χP true n - χP true 0 = (n : ℝ) * tailK +
        (n : ℝ)^2 / 2 * κ p p - (n : ℝ) / 2 * omegaK
      induction n with
      | zero => simp
      | succ n ih =>
          have hs := actualRRHorizontalPowerTailChi_full_step C₀ hregular hdim hSmooth
            P A hConnected ν0 hν0Hom hν0Pos p hp true d ps n
          rw [actualRRHorizontalHeadRestrictionLine_degree] at hs
          change χP true (n+1) - χP true n =
            (1 : ℝ) * (tailK + ((n : ℝ)+1) * κ p p + bE) at hs
          rw [one_mul] at hs
          push_cast
          nlinarith only [hs, ih, hb]

include eOmega hcanonical hp in
/-- Whole integer head on the literal fixed list, with original χ torsions. -/
theorem actualRRFixedHorizontalWholeHeadHaarChi_intersection :
    χWord (p :: ps) - χWord ps =
      (d p : ℝ) * tailK + (d p : ℝ)^2 / 2 * κ p p - (d p : ℝ) / 2 * omegaK := by
  cases hz : d p with
  | ofNat n =>
      have h := horizontalPower_quadratic C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos omega_rel eOmega hcanonical d ps p hp true n
      rw [actualRRHorizontalPowerTailChi_zero] at h
      simpa only [hz, Int.cast_natCast, actualRRFixedWordChi,
        actualRRHorizontalPowerTailChi, actualRRHorizontalPowerTailPacket,
        horizontalQuadraticLines% actualRRFiniteSheafList,
        horizontalQuadraticLines% actualRRIntegerPrimeSheaf,
        horizontalQuadraticNorm% actualRRFiniteSignedNormList, dif_pos hp] using h
  | negSucc n =>
      have h := horizontalPower_quadratic C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos omega_rel eOmega hcanonical d ps p hp false (n+1)
      rw [actualRRHorizontalPowerTailChi_zero] at h
      have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n+1 : ℕ) : ℝ) := by push_cast; ring
      simpa only [hz, hcast, neg_sq, actualRRFixedWordChi,
        actualRRHorizontalPowerTailChi, actualRRHorizontalPowerTailPacket,
        horizontalQuadraticLines% actualRRFiniteSheafList,
        horizontalQuadraticLines% actualRRIntegerPrimeSheaf,
        horizontalQuadraticNorm% actualRRFiniteSignedNormList, dif_pos hp] using h

include eOmega hcanonical hp in
/-- Actual horizontal whole-head quadratic increment, with the genuine
canonical Arakelov presentation rather than a supplied canonical degree. -/
theorem actualRRFixedHorizontalWholeHead_quadratic_increment :
    χWord (p :: ps) - χWord ps =
      rrQuadratic I omega_rel (χ 0) (actualRRFixedWordDivisor C d (p :: ps)) -
        rrQuadratic I omega_rel (χ 0) (actualRRFixedWordDivisor C d ps) := by
  rw [actualRRFixedHorizontalWholeHeadHaarChi_intersection C hregular hdim hSmooth
    P A hConnected ν0 hν0Hom hν0Pos omega_rel eOmega hcanonical d ps p hp]
  rw [(horizontalQuadraticTerminal% actualRRFixedWordDivisor_cons) C d p ps,
    rrQuadratic_add, (I).symm (actualRRFixedWordDivisor C d ps)
      (includeFinite Prime (InfinitePlace K) (Finsupp.single p (d p))), (I).sub_right,
    horizontalSingle_pair_word C hregular hdim hSmooth P A hConnected p (d p) d ps,
    horizontalSingle_pair_single C hregular hdim hSmooth P A hConnected p p (d p) (d p),
    horizontalSingle_pair_multiple C hregular hdim hSmooth P A hConnected p (d p) omega_rel]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
