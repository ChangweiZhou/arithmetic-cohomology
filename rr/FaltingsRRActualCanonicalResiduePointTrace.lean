import FaltingsRRActualCanonicalResidueConeQuotient
import FaltingsRROriginalCartierDualSeqDelta
import FaltingsRROriginalCartierUnitQuotientH0
import FaltingsRROriginalPointQuotientEvaluation
import FaltingsRRActualAdjunctionPointPairings
import FaltingsOriginalDeltaSquare

/-! SOURCE ONLY / UNCOMPILED. The actual canonical dfG/fG point vector is
read by the original S6 trace after the original insertion connecting map.
The proof first evaluates the original point cone class against the actual
global unit. It then uses the separately proved geometric quotient identity.
No final adjoint square, trace value, arbitrary scalar or chosen pairing is
assumed. The source graph remains incomplete while the literal quotient and
dual-boundary dependencies are still being connected in their own owners. -/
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
local macro "pointConeData%" n:ident : term =>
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

local notation "CD" => originalCartierTotalDualCone C E w.embedding
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)


local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "hS" => arithmeticSerreTarget_locallyRankOne C _ (E).cartier
local notation "φ" => baseHom (complexFibreMap C₀ w.embedding)
local notation "qE" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "S1" => insertionSequence qE (complexLine C₀ w.embedding S)
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app
    (complexLine C₀ w.embedding S)) := closedImmersion_unit_epi qE _
      (complexLine_locallyRankOne C₀ w.embedding S hS)
local notation "hs1" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction qE).unit.app (complexLine C₀ w.embedding S))
local notation "PB0" => originalAdjunctionPointPairB0 C hregular hdim w p hp
local notation "oneH" => originalAdjunctionPointUnitH0 C w.embedding
local notation "rE" => actualRRCanonicalResidueEvaluationEquiv C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp
local notation "localExp" => actualRRCanonicalResidueLocalClassExponent
  C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp
local notation "eps" => actualRRCanonicalResidueConeExponent
  C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp
local notation "zH[" j "]" => actualRRCanonicalResiduePointConeClass C hregular hdim w p hp j
local notation "z[" j "]" => (pointConeData% originalPointCartierConeTerm) C E w.embedding j
local notation "hz[" j "]" => (pointConeData% originalPointCartierConeTerm_closed) C E w.embedding j
local notation "Ppoly" => (pointConeData% originalPointPolyData) C w.embedding
local notation "TP" => (totT ℂ C.dimension Ppoly (allSlots Ppoly) (allSlots_ok Ppoly)).complex
local notation "CP" => originalCartierTotalPrimalCone C E w.embedding
local notation "inrP" => mappingCone.inr (originalCartierTotalPrimalArrow C E w.embedding)
local notation "qP" => originalCartierPrimalConeQuotientPointH0 C E w.embedding
local notation "qD" => originalCartierDualConeQuotientPointH0 C E w.embedding
local notation "uE" => actualRRRestrictionUnitMetricEvaluationEquiv C₀ E w.embedding

/-- The actual original kappa/H class paired against ANY original primal
class. This is the already fixed augmentation formula, not residue duality. -/
private theorem actualRRCanonicalResidueConeClass_pairing (j : J)
    (X : (CP).homology 0) :
    originalCartierConeHomologyPairing C E w.embedding
      ((eqToIso (congrArg (CD).homology
        (show c=n-1 by have h := C.codimension_add_one; omega))).hom zH[j]) X =
      -uE (qP X) j := by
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
  have hcancel : (eqToIso (congrArg (CD).homology
      (show c=n-1 by have h := C.codimension_add_one; omega))).hom zH[j] =
      originalCartierTotalCycleClass CD (n-1) z[j]
        (by simpa only [show n-1+1=n by omega] using hz[j]) := by
    change (eqToIso (congrArg (CD).homology
      (show n-1=c by have h := C.codimension_add_one; omega))).inv
        ((eqToIso (congrArg (CD).homology
          (show n-1=c by have h := C.codimension_add_one; omega))).hom _) = _
    rw [← ModuleCat.comp_apply,Iso.hom_inv_id,ModuleCat.id_apply]
  rw [hcancel,originalCartierConeHomologyPairing_totalCycle]
  rw [ArithCoh.Faltings.RRPointOriginalApplication.originalPointCartierConePairing_augmentation
    C E w.embedding j x.val hx]
  rw [originalCartierPrimalConeQuotientPointH0_evaluation C E w.embedding j x.val hx]

/-- The original trace of the actual supported image of the original point
private theorem actualRRCanonicalResiduePointCone_trace (j : J) :
    PB0 (PointPair.seqδ φ S1 hs1 (qD zH[j])) oneH = -1 := by
  let Y : (TP).homology 0 := (originalCartierUnitTotalPointH0 C E w.embedding).symm oneH
  have h := originalCartierConeHomologyPairing_dualSeqDelta C E w.embedding zH[j] Y
  have hu : originalCartierUnitTotalPointH0 C E w.embedding Y = oneH :=
    LinearEquiv.apply_symm_apply _ _
  rw [hu] at h
  change _ = PB0 (PointPair.seqδ φ S1 hs1 (qD zH[j])) oneH at h
  rw [← h,actualRRCanonicalResidueConeClass_pairing]
  rw [originalCartierPrimalConeQuotientPointH0_inr_unit_evaluation]

/-- Particular geometric residue normalization, with all three computed
local signs and the original cone-triangle minus retained. This is the
literal input used by the signed trace sum, not an assumed residue formula. -/
theorem actualRRCanonicalResiduePoint_trace (j : J) :
    PB0 (PointPair.seqδ φ S1 hs1 ((rE).symm (Pi.single j 1))) oneH =
      (-1 : ℂ)^eps j := by
  have hq : qD zH[j] = (-1 : ℂ)^localExp j • (rE).symm (Pi.single j 1) := by
    apply (rE).injective
    rw [actualRRCanonicalResiduePoint_coneQuotient C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp j,
      map_smul,LinearEquiv.apply_symm_apply]
    ext k
    by_cases h : k=j
    · subst k; simp only [Pi.single_eq_same,Pi.smul_apply,smul_eq_mul,mul_one]
    · simp only [Pi.single_eq_of_ne h,Pi.smul_apply,smul_eq_mul,mul_zero]
  have ht := actualRRCanonicalResiduePointCone_trace C hregular hdim w p hp j
  rw [hq] at ht
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at ht
  let a : ℂ := (-1 : ℂ)^localExp j
  have haa : a*a=1 := by dsimp [a]; rw [← mul_pow]; simp
  calc
    PB0 (PointPair.seqδ φ S1 hs1 ((rE).symm (Pi.single j 1))) oneH =
        a * (a * PB0 (PointPair.seqδ φ S1 hs1 ((rE).symm (Pi.single j 1))) oneH) := by
      rw [← mul_assoc,haa,one_mul]
    _ = a * (-1) := by rw [ht]
    _ = (-1 : ℂ)^eps j := by
      rw [actualRRCanonicalResidueConeExponent_eq,pow_succ]
      rfl

end ArithCoh.Faltings.RiemannRochConstruction
