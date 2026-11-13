import FaltingsRRActualAdjunctionSignedTrace
import FaltingsRRActualAdjunctionProductTrace

/-! PRIVATE SOURCE CONSUMER / UNCOMPILED / INCOMPLETE IMPORT CHAIN.
The two actual producers are still being completed at source level. This is
only their literal first middle-row consumer, not an assumed adjoint square.
The quotient product is genuine sheaf multiplication and the unit is the
original pullback-unit inverse. The original connecting-map sign is retained
by ProductTrace; the final first-row exponent is zero, not an arbitrary scalar.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct BigOperators
local macro "signedTraceLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (signedTraceLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (signedTraceLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (w : InfinitePlace K)
  (p : (signedTraceLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (signedTraceLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (signedTraceLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "Lω" => (signedTraceLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
local instance : Fintype J := Fintype.ofFinite _
local notation "hS" => arithmeticSerreTarget_locallyRankOne C _ (E).cartier

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => baseHom (complexFibreMap C₀ w.embedding)
local notation "qE" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "S1" => insertionSequence qE (complexLine C₀ w.embedding S)
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app
    (complexLine C₀ w.embedding S)) := closedImmersion_unit_epi qE _
      (complexLine_locallyRankOne C₀ w.embedding S hS)
local notation "hs1" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app (complexLine C₀ w.embedding S))
local notation "RW" => HR φ (S1).X₃ 0
local notation "PB0" => originalAdjunctionPointPairB0 C hregular hdim w p hp
local notation "oneH" => originalAdjunctionPointUnitH0 C w.embedding
local notation "rE" => actualRRCanonicalResidueEvaluationEquiv C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp
local notation "eps" => actualRRCanonicalResidueConeExponent C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp


/-- The first middle square uses the original restriction/connecting arrows
without an additional sign. All original geometric arguments are retained
in the public interface used by the three-row determinant consumer. -/
def originalAdjunctionPointPair_q_exponent : ℕ :=
  (fun (_ : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
      P A hConnected omega_rel eOmega)
    (_ : InfinitePlace K) (_ : (C.f p.1).asIdeal = ⊥) => 0) hcanonical w hp

local notation "S0" => insertionSequence qE (complexLine C₀ w.embedding O)
local notation "PQ" => actualRRCanonicalSignedResidueEvaluationPairing
  C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp eps

/-- Literal first middle adjoint equation for the original two Cartier rows.
No compatibility field is supplied: finite signed trace evaluation and the
actual global multiplication/connecting square are the named producers. -/
theorem originalAdjunctionPointPair_q_adjoint
    (r : RW) (b : HR φ (complexLine C₀ w.embedding O) 0) :
    PQ r (PointPair.seqG φ S0 0 b) =
      (-1 : ℂ) ^ originalAdjunctionPointPair_q_exponent C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp *
      PB0 (PointPair.seqδ φ S1 hs1 r) b := by
  calc
    PQ r (PointPair.seqG φ S0 0 b) =
        originalAdjunctionBoundaryTrace C hregular hdim w p hp
          (originalAdjunctionSupportedProduct C E w.embedding r
            (PointPair.seqG φ S0 0 b)) :=
      (originalAdjunctionBoundaryTrace_product C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp r
        (PointPair.seqG φ S0 0 b)).symm
    _ = PB0 (PointPair.seqδ φ S1 hs1 r) b := by
      exact originalAdjunctionProductTrace_q C hregular hdim w p hp r b
    _ = (-1 : ℂ) ^ originalAdjunctionPointPair_q_exponent C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp *
          PB0 (PointPair.seqδ φ S1 hs1 r) b := by
      simp only [originalAdjunctionPointPair_q_exponent, pow_zero, one_mul]

end ArithCoh.Faltings.RiemannRochConstruction
