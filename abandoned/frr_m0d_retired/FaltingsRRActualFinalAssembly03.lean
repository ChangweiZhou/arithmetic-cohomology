import FaltingsRRActualTerminalFold
import FaltingsRRActualCanonicalPresentationGlobal
import FaltingsRRVerticalQuadraticHead
import FaltingsRRHorizontalQuadraticHead

/-! PRIVATE SOURCE-CONNECTED WHOLE-PROOF DRAFT. NOT COMPILED OR ACCEPTED.

The horizontal, vertical and infinite increment owners have source bodies
using the SAME original Haar chi, Green norm fold and intersection. The
particular original signed Cartier residue representative and both original
insertion/Serre rows now have their concrete source connections. No downstream
declaration is a hypothesis, axiom or admitted body in this file. Kernel
validation of the exact selected whole-proof dependency closure is still required.

The terminal consumer contains no arbitrary chi, intersection, norm family,
local increment premise, canonical-degree formula, or insertion isometry.
It uses exactly the original computed finite norm fold and then the actual
weighted infinity scaling. A chosen genuine residue-metrized canonical
Arakelov divisor is retained as geometric object data, not as an RR formula.
This is divisor-family RR, not full arbitrary-line presentation descent.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings
open ArithCoh.Faltings.Calculus ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical
local macro "finalLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "finalFold%" n:ident : term =>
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
local notation "Prime" => (finalLines% actualRRPrime) C₀
local notation "Divisor" => (finalLines% actualRRDivisor) C₀
local instance (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda (C.toProjectiveFlatRelativeCurve) w.embedding (complexLine (C.toProjectiveFlatRelativeCurve) w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : ((finalLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (finalLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
local notation "I" => actualRRIntersection C₀ hregular hdim hSmooth P A hConnected
local notation "χ" => actualRRGreenHaarChi C₀ hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos
local notation "χWord" => actualRRFixedWordChi C hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos
local notation "wordD" => actualRRFixedWordDivisor C

include eOmega hcanonical in
/-- Source-level terminal induction on the SAME list that defines the norm.
Every increment is supplied by its concrete source proof, not a premise.
The norm is not defined by this recurrence. Kernel validation is pending. -/
theorem actualRRFixedWord_riemannRoch (d : Prime →₀ ℤ) (ps : List Prime) :
    χWord d ps = rrQuadratic I omega_rel (χ 0) (wordD d ps) := by
  induction ps with
  | nil =>
      rw [(finalFold% actualRRFixedWordChi_nil) C hregular hdim hSmooth
        P A hConnected ν0 hν0Hom hν0Pos d]
      change χ 0 = rrQuadratic I omega_rel (χ 0) 0
      exact (rrQuadratic_zero I omega_rel (χ 0)).symm
  | cons p ps ih =>
      have hstep : χWord d (p :: ps) - χWord d ps =
          rrQuadratic I omega_rel (χ 0) (wordD d (p :: ps)) -
            rrQuadratic I omega_rel (χ 0) (wordD d ps) := by
        by_cases hp : (C.f p.1).asIdeal = ⊥
        · exact actualRRFixedHorizontalWholeHead_quadratic_increment
            C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
            omega_rel eOmega hcanonical d ps p hp
        · exact actualRRFixedVerticalWholeHead_quadratic_increment
            C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
            omega_rel eOmega d ps p hp
      linarith only [ih, hstep]

include eOmega hcanonical in
/-- The numerical finite-divisor statement uses the actual support word once.
It does not require a stronger arbitrary-presentation descent theorem. -/
theorem actualRRGreenHaarChi_finite_riemannRoch (d : Prime →₀ ℤ) :
    χ (includeFinite Prime (InfinitePlace K) d) =
      rrQuadratic I omega_rel (χ 0) (includeFinite Prime (InfinitePlace K) d) := by
  have h := actualRRFixedWord_riemannRoch C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos omega_rel eOmega hcanonical d d.support.toList
  rw [(finalFold% actualRRFixedWordDivisor_support) C d,
    (finalFold% actualRRFixedWordChi_support) C hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos d] at h
  exact h

variable (σ : K →+* ℂ) (hGI : GeometricallyIrreducible (genericFibreMap (C.toProjectiveFlatRelativeCurve)))

include eOmega hcanonical σ hGI in
/-- Actual divisor-family RR endpoint in the source-connected draft.
The whole selected dependency closure and this theorem remain unvalidated.
The actual weighted Haar scaling removes only the infinite defect; the finite
defect is discharged by the actual same-word proof above, not assumed zero. -/
theorem actualFaltingsRiemannRoch (D : Divisor) :
    χ D = (I).pair D (D - omega_rel) / 2 + χ 0 := by
  rcases D with ⟨d,r⟩
  have hf := actualRRGreenHaarChi_finite_riemannRoch C hregular hdim hSmooth
    P A hConnected ν0 hν0Hom hν0Pos omega_rel eOmega hcanonical d
  have hi := actualRRGreenHaarChi_quadratic_defect_infinite C hregular hdim hSmooth
    P A hConnected ν0 hν0Hom hν0Pos σ hGI omega_rel eOmega d r
  change χ (d,0) = rrQuadratic I omega_rel (χ 0) (d,0) at hf
  rw [hf, sub_self] at hi
  change χ (d,r) - ((I).pair (d,r) ((d,r) - omega_rel) / 2 + χ 0) = 0 at hi
  exact sub_eq_zero.mp hi

end ArithCoh.Faltings.RiemannRochConstruction
