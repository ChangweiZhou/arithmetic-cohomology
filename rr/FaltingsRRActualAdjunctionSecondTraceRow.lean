import FaltingsRROriginalCartierConeCycleNormalization
import FaltingsRROriginalCartierDualQuotientBijective
import FaltingsRROriginalCartierConeHomologySeqDelta
import FaltingsRROriginalPointQuotientEvaluation
import FaltingsRRActualCanonicalResiduePointTrace
import FaltingsRRActualAdjunctionPointPairings
import FaltingsOriginalDeltaSquare

/-! SOURCE ONLY / UNCOMPILED / GEOMETRIC LEAF CONNECTION PENDING.
The actual two-cone pairing is expanded in the SAME original geometric
point cone classes. Its quotient coordinate is the given geometric dfG/fG
coordinate, never a trace-selected basis. The local class exponent and its
one extra cone minus sign are kept separate.

At creation the two named local leaves (original quotient evaluation and
actual canonical point cone quotient/exponent) are being completed in their
separate owners. The literal consumers below do not introduce either as a
hypothesis; this file does not certify that the source dependency graph is
complete until those bodies have been delivered and reconciled.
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
open HomologicalComplex CochainComplex ArithCoh.PNSerre
open scoped Classical TensorProduct BigOperators
local macro "signedTraceLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "secondTraceData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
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
local notation "S0" => insertionSequence qE (complexLine C₀ w.embedding O)
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app
    (complexLine C₀ w.embedding O)) := closedImmersion_unit_epi qE _
      (complexLine_locallyRankOne C₀ w.embedding O (locallyRankOne_unit C.X))
local notation "hs0" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app (complexLine C₀ w.embedding O))
local notation "BU" => HR φ (S0).X₃ 0
local notation "RW" => HR φ (S1).X₃ 0
local notation "PA1" => originalAdjunctionPointPairA1 C hregular hdim w p hp
local notation "rE" => actualRRCanonicalResidueEvaluationEquiv C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp
local notation "uE" => actualRRRestrictionUnitMetricEvaluationEquiv C₀ E w.embedding
local notation "localExp" => actualRRCanonicalResidueLocalClassExponent
  C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp
local notation "eps" => actualRRCanonicalResidueConeExponent C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp
local notation "PQ" => actualRRCanonicalSignedResidueEvaluationPairing
  C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp eps
local instance : Algebra (𝓞 K) ℂ :=
  (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
local notation "CP" => originalCartierTotalPrimalCone C E w.embedding
local notation "CD" => originalCartierTotalDualCone C E w.embedding
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)
local notation "qP" => originalCartierPrimalConeQuotientPointH0 C E w.embedding
local notation "qD" => originalCartierDualConeQuotientPointH0 C E w.embedding
local notation "Qpoly" => (secondTraceData% originalPointCommonPolyData) C E w.embedding
local notation "GQ" => (ArithCoh.PNSerre.totG ℂ C.dimension Qpoly
  (ArithCoh.PNSerre.allSlots Qpoly) (ArithCoh.PNSerre.allSlots_ok Qpoly)).complex
local notation "z[" j "]" => (secondTraceData% originalPointCartierConeTerm) C E w.embedding j
local notation "hz[" j "]" => (secondTraceData% originalPointCartierConeTerm_closed) C E w.embedding j

/-- Only the retained equality n-1=c, with no formal shift or sign. -/
private def secondDualDegree : (CD).homology (n-1) ≃ₗ[ℂ] (CD).homology c :=
  (eqToIso (congrArg (fun k : ℤ => (CD).homology k)
    (show n-1=c by have h := C.codimension_add_one; omega))).toLinearEquiv

private def secondConePairing : (CD).homology c →ₗ[ℂ] Module.Dual ℂ ((CP).homology 0) :=
  (originalCartierConeHomologyPairing C E w.embedding).comp
    (secondDualDegree C hregular hdim w p hp).symm.toLinearMap

/-- These are the original kappa/H point cone classes, not a basis chosen
from the pairing. -/
private def secondPointClass (j : J) : (CD).homology c :=
  secondDualDegree C hregular hdim w p hp
    (originalCartierTotalCycleClass CD (n-1) z[j]
      (by simpa only [show n-1+1=n by omega] using hz[j]))

/-- The sole geometric numerator attachment. Its proof is the separate
actual primitive/roof quotient comparison, with its computed local sign. -/
private theorem secondPointClass_coordinate (j : J) :
    rE (qD (secondPointClass C hregular hdim w p hp j)) =
      Pi.single j ((-1 : ℂ) ^ localExp j) := by
  simpa only [secondPointClass,secondDualDegree] using
    actualRRCanonicalResiduePoint_coneQuotient C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp j

/-- The denominator is the literal original quotient evaluation. Every
private theorem secondPointClass_pairing (j : J) (X : (CP).homology 0) :
    secondConePairing C hregular hdim w p hp
      (secondPointClass C hregular hdim w p hp j) X = -uE (qP X) j := by
  obtain ⟨v,hv⟩ := (ModuleCat.epi_iff_surjective ((CP).sc 0).homologyπ).1 inferInstance X
  let x := ((CP).sc 0).moduleCatCyclesIso.hom v
  have hx : (CP).d 0 1 x.val = 0 := by simpa using x.property
  have hclass : originalCartierTotalCycleClass CP 0 x.val hx = X := by
    calc
      originalCartierTotalCycleClass CP 0 x.val hx = ((CP).sc 0).homologyπ v := by
        change ((CP).sc 0).homologyπ (((CP).sc 0).moduleCatCyclesIso.inv
          (((CP).sc 0).moduleCatCyclesIso.hom v)) = _
        rw [← ModuleCat.comp_apply,Iso.hom_inv_id,ModuleCat.id_apply]
      _ = X := hv
  rw [← hclass]
  simp only [secondConePairing,secondPointClass,LinearMap.comp_apply,
    LinearEquiv.symm_apply_apply]
  rw [originalCartierConeHomologyPairing_totalCycle]
  rw [ArithCoh.Faltings.RRPointOriginalApplication.originalPointCartierConePairing_augmentation
    C E w.embedding j x.val hx]
  rw [originalCartierPrimalConeQuotientPointH0_evaluation C E w.embedding j x.val hx]

/-- Actual geometric point classes span because the SAME geometric quotient
is bijective and their original residue evaluations are signed singletons. -/
private theorem secondPointClass_expansion (Z : (CD).homology c) :
    Z = ∑ j : J, (rE (qD Z) j * (-1 : ℂ)^localExp j) •
      secondPointClass C hregular hdim w p hp j := by
  apply (originalCartierDualConeQuotientPointH0_bijective C E w.embedding).1
  apply (rE).injective
  ext j
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [secondPointClass_coordinate]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same,mul_assoc,← mul_pow]
    simp
  · intro k hk hkj
    rw [Pi.single_eq_of_ne (Ne.symm hkj),mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- SAME cone pairing equals the actual signed dfG/fG point pairing on all
classes. No adjoint square or metric identity is assumed. -/
theorem originalCartierConeHomologyPairing_residue
    (Z : (CD).homology c) (X : (CP).homology 0) :
    secondConePairing C hregular hdim w p hp Z X = PQ (qD Z) (qP X) := by
  have he : ∀ j : J, eps j = localExp j + 1 := by
    intro j
    rfl
  conv_lhs => rw [secondPointClass_expansion C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp Z]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp_rw [secondPointClass_pairing]
  rw [actualRRCanonicalSignedResidueEvaluationPairing_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j,pow_succ]
  ring

/-- After the ORIGINAL cone triangle and original HR connecting map are
both read back, the remaining middle-row exponent is zero. The geometric
per-point exponents are retained separately in PQ, never discarded. -/
def originalAdjunctionPointPair_delta_exponent : ℕ :=
  (fun (_ : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
      P A hConnected omega_rel eOmega)
    (_ : InfinitePlace K) (_ : (C.f p.1).asIdeal = ⊥) => 0) hcanonical w hp

/-- Literal SECOND adjoint square for the original two Cartier rows.
The dual restriction arrow is the actual right-roof quotient of inr; the
primal boundary is the actual minus-first cone boundary read through its
original Cech/Ext connecting map. Their trace is the SAME normalized S6
trace, and the final quotient pairing is the genuine signed residue pairing. -/
theorem originalAdjunctionPointPair_delta_adjoint
    (y : HR φ (complexLine C₀ w.embedding S) 0) (x : BU) :
    PQ (PointPair.seqG φ S1 0 y) x =
      (-1 : ℂ)^originalAdjunctionPointPair_delta_exponent C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp *
      PA1 y (PointPair.seqδ φ S0 hs0 x) := by
  let Y : (GQ).homology c := (originalCartierCommonDualTotalPointH0 C E w.embedding).symm y
  let X : (CP).homology 0 := (qP).symm x
  let Z : (CD).homology c :=
    homologyMap (mappingCone.inr (originalCartierTotalDualArrow C E w.embedding)) c Y
  have hX : qP X = x := LinearEquiv.apply_symm_apply _ _
  have hY : originalCartierCommonDualTotalPointH0 C E w.embedding Y = y :=
    LinearEquiv.apply_symm_apply _ _
  have hZ : qD Z = PointPair.seqG φ S1 0 y := by
    rw [show Z = homologyMap
      (mappingCone.inr (originalCartierTotalDualArrow C E w.embedding)) c Y from rfl,
      originalCartierDualConeQuotientPointH0_inr,hY]
  have hpair : secondConePairing C hregular hdim w p hp Z X =
      originalPointSerrePairing1 C (immersionIdealSheaf (E).ι) (E).cartier w.embedding
        (originalCartierCommonDualTotalPointH0 C E w.embedding Y)
        ((originalCartierIdealPointKernel1 C E w.embedding).symm
          (PointPair.seqδ φ S0 hs0 (qP X))) := by
    change originalCartierConeHomologyPairing C E w.embedding
      ((eqToIso (congrArg (CD).homology
        (show n-1=c by have h := C.codimension_add_one; omega))).inv Z) X = _
    exact originalCartierConeHomologyPairing_seqDelta C E w.embedding Y X
  calc
    PQ (PointPair.seqG φ S1 0 y) x =
        secondConePairing C hregular hdim w p hp Z X := by
      rw [originalCartierConeHomologyPairing_residue C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp Z X,hZ,hX]
    _ = PA1 y (PointPair.seqδ φ S0 hs0 x) := by
      rw [hpair,hY,hX]
      rfl
    _ = (-1 : ℂ)^originalAdjunctionPointPair_delta_exponent C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp *
          PA1 y (PointPair.seqδ φ S0 hs0 x) := by
      simp only [originalAdjunctionPointPair_delta_exponent,pow_zero,one_mul]

end ArithCoh.Faltings.RiemannRochConstruction
