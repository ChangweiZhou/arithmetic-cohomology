import FaltingsRRVerticalFixedPowerChi
import FaltingsRRVerticalRestrictionIntersection
import FaltingsRRActualTerminalFold

/-! SOURCE ONLY / UNCOMPILED. The complete vertical HEAD of the original
fixed signed prime-power/list fold. Both signs and zero are covered by the
same literal finite06 norm packet. Its original Haar chi is transported only
through the original arithmetic associator/unit/evaluation isomorphisms.
The native finite-zero-scheme restriction degrees are evaluated at the same
actual I04 kernel; the canonical correction is the actual two-Cartier-row
S3B calculation applied to the genuine eOmega presentation.

There is no arbitrary chi, norm family, isometry, numerical canonical degree,
restriction readback, or recurrence premise. This is a fixed-word theorem,
not an arbitrary-prime successor theorem for a reordered support.toList.
TerminalFold's original divisor and chi definitions are imported unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical BigOperators

local macro "verticalQuadraticLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalQuadraticEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalQuadraticNative%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalQuadraticDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalQuadraticTerminal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualTerminalFold
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Prime" => (verticalQuadraticLines% actualRRPrime) (C₀)
local notation "Divisor" => (verticalQuadraticLines% actualRRDivisor) (C₀)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap ((C.toProjectiveFlatRelativeCurve))))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint (C₀) w.embedding) :=
  complexRationalPointTopology (C₀) w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition ((C.toProjectiveFlatRelativeCurve)) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity ((C.toProjectiveFlatRelativeCurve)) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint ((C.toProjectiveFlatRelativeCurve)) w.embedding))
local notation "I" => actualRRIntersection (C₀) hregular hdim hSmooth P A hConnected
local notation "κ" => actualRRPrimeIntersectionKernel (C₀) hregular hdim hSmooth P A hConnected

/-- Literal single-prime evaluation of the already constructed I04.
The infinite term vanishes because this actual prime has generic degree zero. -/
private theorem verticalSingle_pair
    (p : Prime) (hp : (C.f p.1).asIdeal ≠ ⊥) (z : ℤ) (D : Divisor) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z)) D =
      (z : ℝ) * D.1.sum (fun q n => (n : ℝ) * κ p q) := by
  change finiteKernelPair κ (Finsupp.single p z) D.1 +
      finiteGenericDegree ((verticalQuadraticEuler% actualRRPrimeGenericDegree)
        (C₀) hregular hdim) (Finsupp.single p z) * archFibreMass D.2 +
      finiteGenericDegree ((verticalQuadraticEuler% actualRRPrimeGenericDegree)
        (C₀) hregular hdim) D.1 * archFibreMass 0 = _
  simp [finiteKernelPair, finiteGenericDegree,
    (verticalQuadraticEuler% actualRRPrimeGenericDegree_vertical) (C₀) hregular hdim p hp]

private theorem verticalSingle_pair_single
    (p : Prime) (hp : (C.f p.1).asIdeal ≠ ⊥) (z : ℤ) (q : Prime) (t : ℤ) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z))
      (includeFinite Prime (InfinitePlace K) (Finsupp.single q t)) =
      (z : ℝ) * (t : ℝ) * κ p q := by
  rw [verticalSingle_pair C hregular hdim hSmooth P A hConnected p hp z]
  change (z : ℝ) * (Finsupp.single q t).sum (fun r n => (n : ℝ) * κ p r) = _
  rw [Finsupp.sum_single_index (by simp)]
  ring

private theorem verticalSingle_pair_support
    (p : Prime) (hp : (C.f p.1).asIdeal ≠ ⊥) (z : ℤ) (D : Divisor) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z)) D =
      (z : ℝ) * (D.1.support.toList.map (fun q => (D.1 q : ℝ) * κ p q)).sum := by
  rw [verticalSingle_pair C hregular hdim hSmooth P A hConnected p hp z]
  simp only [Finsupp.sum, Finset.sum_map_toList]

/-- This evaluates the literal list sum, so repeated primes and zero or
negative integer coefficients require neither sorting nor norm descent. -/
private theorem verticalSingle_pair_word
    (p : Prime) (hp : (C.f p.1).asIdeal ≠ ⊥) (z : ℤ)
    (d : Prime →₀ ℤ) (ps : List Prime) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z))
      (actualRRFixedWordDivisor C d ps) =
      (z : ℝ) * (ps.map (fun q => (d q : ℝ) * κ p q)).sum := by
  induction ps with
  | nil =>
      have hzero : actualRRFixedWordDivisor C d [] = 0 := by
        simp [actualRRFixedWordDivisor, includeFinite]
      rw [hzero, (I).zero_right]
      simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons q qs ih =>
      rw [(verticalQuadraticTerminal% actualRRFixedWordDivisor_cons) C d q qs,
        (I).add_right, ih,
        verticalSingle_pair_single C hregular hdim hSmooth P A hConnected p hp z q (d q)]
      simp only [List.map_cons, List.sum_cons]
      ring

variable
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda ((C.toProjectiveFlatRelativeCurve)) w.embedding (complexLine ((C.toProjectiveFlatRelativeCurve)) w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : ((verticalQuadraticLines% actualRRDivisor) ((C.toProjectiveFlatRelativeCurve))))
  (eOmega : (verticalQuadraticLines% actualRRDivisorSheaf) ((C.toProjectiveFlatRelativeCurve))
    hregular hdim omega_rel ≅ omegaAdj C)
  (d : ((verticalQuadraticLines% actualRRPrime) ((C.toProjectiveFlatRelativeCurve))) →₀ ℤ) (ps : List ((verticalQuadraticLines% actualRRPrime) ((C.toProjectiveFlatRelativeCurve)))) (p : ((verticalQuadraticLines% actualRRPrime) ((C.toProjectiveFlatRelativeCurve)))) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "χWord" qs:arg => actualRRFixedWordChi C hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos d qs
local notation "χ" => actualRRGreenHaarChi (C₀) hregular hdim hSmooth
  P A hConnected ν0 hν0Hom hν0Pos
local notation "Tail" => (verticalQuadraticLines% actualRRFiniteSheafList)
  (C₀) hregular hdim d ps
local notation "hTail" => (verticalQuadraticLines% actualRRFiniteSheafList_locallyRankOne)
  (C₀) hregular hdim d ps
local notation "logNv" => Real.log (Ideal.absNorm
  ((verticalQuadraticDegree% actualRRVerticalPlace) (C₀) p hp).asIdeal : ℝ)

include eOmega hp in
/-- The actual original Haar-chi head written in the actual I04 coefficients.
All three geometric restriction-degree evaluations are proved applications,
including the genuine canonical divisor and the original native self degree. -/
theorem actualRRFixedVerticalWholeHeadHaarChi_intersection :
    (χWord (p :: ps)) - (χWord ps) =
      (d p : ℝ) * (ps.map (fun q => (d q : ℝ) * κ p q)).sum +
        (d p : ℝ)^2 / 2 * κ p p -
        (d p : ℝ) / 2 *
          (omega_rel.1.support.toList.map (fun q => (omega_rel.1 q : ℝ) * κ p q)).sum := by
  have hχ := actualRRFixedVerticalWholeHeadHaarChi_canonical C hregular hdim hSmooth
    P A hConnected ν0 hν0Hom hν0Pos omega_rel eOmega d ps p hp
  change (χWord (p :: ps)) - (χWord ps) = _ at hχ
  have hTailDegree := actualRRVerticalFiniteWordRestrictionDegree_intersection
    (C₀) hregular hdim hSmooth P A hConnected p hp d ps
  have hSelfDegree := actualRRVerticalPrimeRestrictionDegree_intersection
    (C₀) hregular hdim hSmooth P A hConnected p hp p
  have hOmegaDegree := actualRRVerticalDivisorRestrictionDegree_intersection
    (C₀) hregular hdim hSmooth P A hConnected p hp omega_rel
  calc
    (χWord (p :: ps)) - (χWord ps) =
        ((d p : ℝ) * (actualRRNativeRestrictionDegree (C₀) p hp Tail hTail : ℝ) +
          (d p : ℝ)^2 / 2 *
            (actualRRNativePrimeRestrictionDegree (C₀) p hp hregular hdim p : ℝ) -
          (d p : ℝ) / 2 * ((verticalQuadraticNative% actualRRNativeDivisorRestrictionDegree)
            (C₀) hregular hdim omega_rel p hp : ℝ)) * logNv := hχ
    _ = (d p : ℝ) * ((actualRRNativeRestrictionDegree (C₀) p hp Tail hTail : ℝ) * logNv) +
          (d p : ℝ)^2 / 2 *
            ((actualRRNativePrimeRestrictionDegree (C₀) p hp hregular hdim p : ℝ) * logNv) -
          (d p : ℝ) / 2 * (((verticalQuadraticNative% actualRRNativeDivisorRestrictionDegree)
            (C₀) hregular hdim omega_rel p hp : ℝ) * logNv) := by ring
    _ = _ := by rw [hTailDegree, hSelfDegree, hOmegaDegree]

include eOmega hp in
/-- COMPLETE actual vertical whole-head quadratic increment, on TerminalFold's
exact original chi and divisor carriers. There are no unsolved numerical or
norm compatibility fields. This is the vertical branch of the fixed-chain
induction, not the complete arithmetic RR theorem or the horizontal branch. -/
theorem actualRRFixedVerticalWholeHead_quadratic_increment :
    (χWord (p :: ps)) - (χWord ps) =
      rrQuadratic I omega_rel (χ 0) (actualRRFixedWordDivisor C d (p :: ps)) -
        rrQuadratic I omega_rel (χ 0) (actualRRFixedWordDivisor C d ps) := by
  rw [actualRRFixedVerticalWholeHeadHaarChi_intersection C hregular hdim hSmooth
    P A hConnected ν0 hν0Hom hν0Pos omega_rel eOmega d ps p hp]
  rw [(verticalQuadraticTerminal% actualRRFixedWordDivisor_cons) C d p ps,
    rrQuadratic_add, (I).symm (actualRRFixedWordDivisor C d ps)
      (includeFinite Prime (InfinitePlace K) (Finsupp.single p (d p))), (I).sub_right,
    verticalSingle_pair_word C hregular hdim hSmooth P A hConnected p hp (d p) d ps,
    verticalSingle_pair_single C hregular hdim hSmooth P A hConnected p hp (d p) p (d p),
    verticalSingle_pair_support C hregular hdim hSmooth P A hConnected p hp (d p) omega_rel]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
