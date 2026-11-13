import FaltingsRRActualTerminalFold
import FaltingsRRVerticalQuadraticHead
import FaltingsRRLineBundleHorizontalQuadraticHead
import FaltingsRRComplexFibreConnectedPole

/-! Line-bundle κ_ω endpoint (rewiring of `FaltingsRRActualFinalAssembly03`).

* No `hcanonical`: omega_rel and eOmega are auxiliary data (a divisor of ω).
* κω(D) := I.pair D omega_rel + Σ_{p horizontal} d_p · δ(E_p), where δ(E) is the
  pointwise ω-metric defect `actualRRTraceAdjunctionDefect` (Green metric of
  O(omega_rel) via eOmega over the Green-residue ω metric, at the points of E).
* χ D = (I.pair D D − κω D)/2 + χ 0.
* `hConnected` is produced from hSmooth and hGI by `complexRationalPoint_preconnected`.

The horizontal step uses the trace product formula and the A3 metric identity
`ActualRRTraceAdjunctionIdentity` (one per horizontal prime). -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings
open ArithCoh.Faltings.Calculus ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical
local macro "lbFinalLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "lbFinalFold%" n:ident : term =>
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
local notation "Prime" => (lbFinalLines% actualRRPrime) C₀
local notation "Divisor" => (lbFinalLines% actualRRDivisor) C₀
local instance (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

section General
variable
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda (C.toProjectiveFlatRelativeCurve) w.embedding
      (complexLine (C.toProjectiveFlatRelativeCurve) w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : ((lbFinalLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (lbFinalLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
    omega_rel ≅ omegaAdj C)
local notation "I" => actualRRIntersection C₀ hregular hdim hSmooth P A hConnected
local notation "χ" => actualRRGreenHaarChi C₀ hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos
local notation "χWord" => actualRRFixedWordChi C hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos
local notation "wordD" => actualRRFixedWordDivisor C

/-- δ at a prime: the pointwise ω-metric defect δ(E_p) for a horizontal prime,
and 0 for a vertical prime. -/
def actualRRPrimeTraceDefect (p : Prime) : ℝ :=
  if hp : (C.f p.1).asIdeal = ⊥ then
    actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp
  else 0

/-- **Line-bundle κ_ω**: κω(D) := I.pair D omega_rel + Σ_p d_p · δ(E_p)
(δ = 0 on vertical primes; infinite fibres contribute only through I.pair). -/
def actualRRLineBundleCanonicalPairing (D : Divisor) : ℝ :=
  (I).pair D omega_rel +
    D.1.sum (fun p n => (n : ℝ) *
      actualRRPrimeTraceDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p)

/-- The A3 metric identity at every horizontal prime. -/
def ActualRRTraceAdjunction : Prop :=
  ∀ (p : Prime) (hp : (C.f p.1).asIdeal = ⊥),
    ActualRRTraceAdjunctionIdentity C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp

local notation "δp" => actualRRPrimeTraceDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega

/-- Terminal induction on the SAME list that defines the norm, with the
line-bundle correction. -/
theorem lbRRFixedWord_riemannRoch
    (hA3 : ActualRRTraceAdjunction C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (d : Prime →₀ ℤ) (ps : List Prime) :
    χWord d ps = rrQuadratic I omega_rel (χ 0) (wordD d ps) -
      (ps.map (fun q => (d q : ℝ) * δp q)).sum / 2 := by
  induction ps with
  | nil =>
      rw [(lbFinalFold% actualRRFixedWordChi_nil) C hregular hdim hSmooth
        P A hConnected ν0 hν0Hom hν0Pos d]
      change χ 0 = rrQuadratic I omega_rel (χ 0) 0 - _
      rw [rrQuadratic_zero I omega_rel (χ 0)]
      simp only [List.map_nil, List.sum_nil, zero_div, sub_zero]
  | cons p ps ih =>
      by_cases hp : (C.f p.1).asIdeal = ⊥
      · have hstep := lbRRFixedHorizontalWholeHead_quadratic_increment
          C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
          omega_rel eOmega d ps p hp (hA3 p hp)
        have hδ : δp p =
            actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected
              omega_rel eOmega p hp := by
          unfold actualRRPrimeTraceDefect
          rw [dif_pos hp]
        simp only [List.map_cons, List.sum_cons]
        rw [hδ]
        linarith only [ih, hstep]
      · have hstep := actualRRFixedVerticalWholeHead_quadratic_increment
          C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
          omega_rel eOmega d ps p hp
        have hδ : δp p = 0 := by
          unfold actualRRPrimeTraceDefect
          rw [dif_neg hp]
        simp only [List.map_cons, List.sum_cons, hδ, mul_zero, zero_add]
        linarith only [ih, hstep]

/-- Finite-divisor statement on the support word. -/
theorem lbRRGreenHaarChi_finite_riemannRoch
    (hA3 : ActualRRTraceAdjunction C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (d : Prime →₀ ℤ) :
    χ (includeFinite Prime (InfinitePlace K) d) =
      rrQuadratic I omega_rel (χ 0) (includeFinite Prime (InfinitePlace K) d) -
        d.sum (fun q n => (n : ℝ) * δp q) / 2 := by
  have h := lbRRFixedWord_riemannRoch C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos omega_rel eOmega hA3 d d.support.toList
  rw [(lbFinalFold% actualRRFixedWordDivisor_support) C d,
    (lbFinalFold% actualRRFixedWordChi_support) C hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos d] at h
  rw [h]
  congr 2
  simp only [Finsupp.sum, Finset.sum_map_toList]

variable (σ : K →+* ℂ)
  (hGI : GeometricallyIrreducible (genericFibreMap (C.toProjectiveFlatRelativeCurve)))

include σ hGI in
/-- Line-bundle RR for an arbitrary connectedness witness, from the A3 identity. -/
theorem lbFaltingsRiemannRoch_of_traceAdjunction
    (hA3 : ActualRRTraceAdjunction C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (D : Divisor) :
    χ D = ((I).pair D D -
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hConnected
        omega_rel eOmega D) / 2 + χ 0 := by
  rcases D with ⟨d, r⟩
  have hf := lbRRGreenHaarChi_finite_riemannRoch C hregular hdim hSmooth
    P A hConnected ν0 hν0Hom hν0Pos omega_rel eOmega hA3 d
  have hi := actualRRGreenHaarChi_quadratic_defect_infinite C hregular hdim hSmooth
    P A hConnected ν0 hν0Hom hν0Pos σ hGI omega_rel eOmega d r
  change χ (d, 0) = rrQuadratic I omega_rel (χ 0) (d, 0) - _ at hf
  have hq : rrQuadratic I omega_rel (χ 0) (d, r) =
      ((I).pair (d, r) (d, r) - (I).pair (d, r) omega_rel) / 2 + χ 0 := by
    unfold rrQuadratic
    rw [(I).sub_right]
  unfold actualRRLineBundleCanonicalPairing
  change χ (d, r) = ((I).pair (d, r) (d, r) - ((I).pair (d, r) omega_rel +
    d.sum (fun p n => (n : ℝ) * δp p))) / 2 + χ 0
  linarith only [hf, hi, hq]

end General

/-! ### The endpoint without a connectedness hypothesis -/

variable
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda (C.toProjectiveFlatRelativeCurve) w.embedding
      (complexLine (C.toProjectiveFlatRelativeCurve) w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : ((lbFinalLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (lbFinalLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
    omega_rel ≅ omegaAdj C)
  (σ : K →+* ℂ)
  (hGI : GeometricallyIrreducible (genericFibreMap (C.toProjectiveFlatRelativeCurve)))
local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon
local notation "χ'" => actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos

include σ in
/-- **Line-bundle Faltings–Riemann–Roch** (no `hcanonical`, no connectedness
hypothesis), from the A3 metric identity at every horizontal prime:
χ D = (I.pair D D − κω D)/2 + χ 0. -/
theorem lbFaltingsRiemannRoch_of_traceAdjunction'
    (hA3 : ActualRRTraceAdjunction C hregular hdim hSmooth P A hCon omega_rel eOmega)
    (D : Divisor) :
    χ' D = ((I').pair D D -
      actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon
        omega_rel eOmega D) / 2 + χ' 0 :=
  lbFaltingsRiemannRoch_of_traceAdjunction C hregular hdim hSmooth P A hCon
    ν0 hν0Hom hν0Pos omega_rel eOmega σ hGI hA3 D

end ArithCoh.Faltings.RiemannRochConstruction
