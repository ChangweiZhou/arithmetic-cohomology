import FaltingsRRActualWholeInfinity
import RequestProject.Faltings.RRVariation
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
PRIVATE WHOLE-ARGUMENT ASSEMBLY. 

This file fixes the terminal proof on the exact tensor/list recursion which
DEFINES the determinant norm. It does not introduce a freely supplied chi,
norm family, intersection pairing, local increment, or compatibility field.

The finite-word theorem and hence the final RR theorem are NOT declared
until the actual horizontal/vertical head applications have proof bodies.
The definitions and infinite telescoping below are the literal terminal
consumer; no invocation of an imaginary finite-head theorem is hidden here.

The finite theorem must also use a CHOSEN genuine canonical Arakelov divisor,
including its literal local residue metric specification from
actualRRCanonicalDivisorPresentationAt. The eOmega in InfinityTermination
below is intentionally only algebraic: that suffices for generic canonical
degree and the infinite step, NOT for horizontal metrized adjunction. No
finite RR theorem with eOmega alone is intended or asserted.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings
open ArithCoh.Faltings.Calculus ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct BigOperators

local macro "terminalLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "terminalNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "terminalHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "Prime" => (terminalLines% actualRRPrime) C.toProjectiveFlatRelativeCurve
local notation "Divisor" => (terminalLines% actualRRDivisor) C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

/-- The divisor of the actual current list, including its original integer
multiplicities and order. No independently sorted divisor norm is evaluated. -/
def actualRRFixedWordDivisor (d : Prime →₀ ℤ) (ps : List Prime) : Divisor :=
  includeFinite Prime (InfinitePlace K) ((ps.map (fun p => Finsupp.single p (d p))).sum)

/-- Original Haar chi on the current actual packet. Its two torsion terms
and its base-field normalization are the original definition, unchanged. -/
def actualRRFixedWordChi (d : Prime →₀ ℤ) (ps : List Prime) : ℝ :=
  (terminalHaar% originalPointNormHaarChi) C.toProjectiveFlatRelativeCurve
    ((terminalLines% actualRRFiniteSheafList) C.toProjectiveFlatRelativeCurve hregular hdim d ps)
    ((terminalLines% actualRRFiniteSheafList_locallyRankOne) C.toProjectiveFlatRelativeCurve hregular hdim d ps)
    (fun w => ((terminalNorm% actualRRFiniteSignedNormList)
      C.toProjectiveFlatRelativeCurve w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim
      (ν0 w) (hν0Hom w) (hν0Pos w) d ps).val)

private theorem actualRRFixedWordDivisor_cons (d : Prime →₀ ℤ) (p : Prime) (ps : List Prime) :
    actualRRFixedWordDivisor C d (p :: ps) =
      actualRRFixedWordDivisor C d ps +
        includeFinite Prime (InfinitePlace K) (Finsupp.single p (d p)) := by
  simp only [actualRRFixedWordDivisor, List.map_cons, List.sum_cons, includeFinite]
  apply Prod.ext
  · exact add_comm _ _
  · simp

private theorem actualRRFixedWordDivisor_support (d : Prime →₀ ℤ) :
    actualRRFixedWordDivisor C d d.support.toList = includeFinite Prime (InfinitePlace K) d := by
  unfold actualRRFixedWordDivisor
  rw [Finset.sum_map_toList]
  exact congrArg (includeFinite Prime (InfinitePlace K)) d.sum_single

private theorem actualRRFixedWordChi_support (d : Prime →₀ ℤ) :
    actualRRFixedWordChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        d d.support.toList =
      actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        (includeFinite Prime (InfinitePlace K) d) := by
  unfold actualRRGreenHaarChi actualRRFixedWordChi
  congr 1
  funext w x
  simp only [actualRRGreenLambdaNorm, includeFinite, Pi.zero_apply, zero_mul, neg_zero,
    Real.exp_zero, one_mul, actualRRFiniteSignedNorm]

private theorem actualRRFixedWordChi_nil (d : Prime →₀ ℤ) :
    actualRRFixedWordChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d [] =
      actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos 0 := by
  have h := actualRRFixedWordChi_support C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos (0 : Prime →₀ ℤ)
  rw [Finsupp.support_zero, Finset.toList_empty] at h
  exact h

/-- The exact finite target in the final induction. This is a proposition,
not a proved theorem, field, or added premise of RR. The two head branches
must prove it from the actual current packets before the theorem is declared. -/
def actualRRFixedWordRRTarget
    (omega_rel : Divisor) (d : Prime →₀ ℤ) (ps : List Prime) : Prop :=
  actualRRFixedWordChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d ps =
    rrQuadratic (actualRRIntersection C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A hConnected) omega_rel
      (actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos 0)
      (actualRRFixedWordDivisor C d ps)

section InfinityTermination
variable
  (σ : K →+* ℂ) (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (omega_rel : ((terminalLines% actualRRDivisor) C.toProjectiveFlatRelativeCurve))
  (eOmega : (terminalLines% actualRRDivisorSheaf) C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)
local notation "I" => actualRRIntersection C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A hConnected
local notation "χ" => actualRRGreenHaarChi C.toProjectiveFlatRelativeCurve hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos

include σ hGI eOmega

/-- Telescope only the actual infinite steps, after the finite word. The
right-hand finite defect is retained; it is not set to zero by a premise. -/
theorem actualRRGreenHaarChi_quadratic_defect_infinite
    (d : Prime →₀ ℤ) (r : InfinitePlace K → ℝ) :
    χ (d, r) - rrQuadratic I omega_rel (χ 0) (d, r) =
      χ (d, 0) - rrQuadratic I omega_rel (χ 0) (d, 0) := by
  let D₀ : Divisor := (d, 0)
  let F : InfinitePlace K → Divisor := fun v =>
    infiniteFibre Prime (InfinitePlace K) v (r v)
  have hstep (D : Divisor) (v : InfinitePlace K) :
      χ (D + F v) - rrQuadratic I omega_rel (χ 0) (D + F v) =
        χ D - rrQuadratic I omega_rel (χ 0) D := by
    have hχ := actualRRGreenHaarChi_infinite_quadratic_increment C hregular hdim hSmooth
      P A hConnected ν0 hν0Hom hν0Pos σ hGI omega_rel eOmega D v (r v)
    have hq := rrQuadratic_vertical_step I omega_rel (χ 0) D (F v)
    change χ (D + F v) = χ D + _ at hχ
    linarith only [hχ, hq]
  have hsum (s : Finset (InfinitePlace K)) :
      χ (D₀ + ∑ v ∈ s, F v) -
        rrQuadratic I omega_rel (χ 0) (D₀ + ∑ v ∈ s, F v) =
      χ D₀ - rrQuadratic I omega_rel (χ 0) D₀ := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, add_zero]
    | @insert v s hv ih =>
        rw [Finset.sum_insert hv]
        have he : D₀ + (F v + ∑ w ∈ s, F w) = (D₀ + ∑ w ∈ s, F w) + F v := by
          abel
        rw [he, hstep]
        exact ih
  have htotal : D₀ + ∑ v : InfinitePlace K, F v = (d, r) := by
    apply Prod.ext
    · simp [D₀, F, Prod.fst_sum, infiniteFibre, includeInfinite]
    · funext v
      simp [D₀, F, Prod.snd_sum, Finset.sum_apply, infiniteFibre, includeInfinite]
  have h := hsum Finset.univ
  rw [htotal] at h
  exact h

end InfinityTermination
end ArithCoh.Faltings.RiemannRochConstruction

/- Named full-type and transitive axiom audits.  -/
#print ArithCoh.Faltings.RiemannRochConstruction.actualRRFixedWordDivisor
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRFixedWordDivisor
#print ArithCoh.Faltings.RiemannRochConstruction.actualRRFixedWordChi
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRFixedWordChi
#print ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenHaarChi_quadratic_defect_infinite
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenHaarChi_quadratic_defect_infinite
