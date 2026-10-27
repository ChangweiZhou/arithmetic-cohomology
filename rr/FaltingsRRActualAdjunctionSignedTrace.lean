import FaltingsRRActualAdjunctionSupportedProduct
import FaltingsRRActualAdjunctionSupportedProductEvaluation
import FaltingsRRActualCanonicalResiduePointTrace

/-! PRIVATE SOURCE CONSUMER / UNCOMPILED / INCOMPLETE IMPORT CHAIN.
The local original trace producer imported above is still under construction.
It is not a supplied premise and is not declared or assumed in this file.
This consumer uses its actual point values to evaluate the SAME original
boundary trace on every supported quotient H0 class, by finite linearity.
The genuine dfG/fG coordinate equivalence is unchanged. No trace-normalized
point basis is chosen.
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

/-- The fixed original trace after the fixed original connecting map. -/
def originalAdjunctionBoundaryTrace : RW →ₗ[ℂ] ℂ where
  toFun z := PB0 (PointPair.seqδ φ S1 hs1 z) oneH
  map_add' x y := by simp only [map_add, LinearMap.add_apply]
  map_smul' c x := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    RingHom.id_apply]

/-- Finite expansion in the original geometrically fixed dfG/fG coordinates.
This equality chooses neither a trace-dual basis nor a new residue vector. -/
private theorem originalAdjunctionResiduePoint_expansion (z : RW) :
    (∑ j : J, rE z j • (rE).symm (Pi.single j 1)) = z := by
  apply (rE).injective
  ext j
  simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp

/-- The actual local trace normalization is consumed at every original point.
This is NOT accepted until the imported particular point theorem is complete
and the whole source chain is validated. -/
theorem originalAdjunctionBoundaryTrace_signedSum (z : RW) :
    originalAdjunctionBoundaryTrace C hregular hdim w p hp z =
      ∑ j : J, rE z j * (-1 : ℂ) ^ eps j := by
  conv_lhs => rw [← originalAdjunctionResiduePoint_expansion C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp z]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun t : ℂ => rE z j * t)
  exact actualRRCanonicalResiduePoint_trace C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp j


/-- The genuine support product has the SAME diagonal signed residue
pairing. Its definition precedes all point evaluation and trace readback. -/
theorem originalAdjunctionBoundaryTrace_product
    (r : RW)
    (x : HR φ (restrictQuot qE (complexLine C₀ w.embedding O)) 0) :
    originalAdjunctionBoundaryTrace C hregular hdim w p hp
      (originalAdjunctionSupportedProduct C E w.embedding r x) =
    actualRRCanonicalSignedResidueEvaluationPairing C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp eps r x := by
  rw [originalAdjunctionBoundaryTrace_signedSum C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp]
  rw [actualRRCanonicalSignedResidueEvaluationPairing_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [actualRRCanonicalResidueEvaluation_product C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp r x j]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
