import FaltingsRRHorizontalTraceRestrictionIntersection

/-! Phase A3: reduction of the A3 metric identity to a per-place frame-norm
identity. The trace line and the datum line have the SAME lattice
(`curveAcyclicQuotientData` and `originalSupportedCanonicalDetData` are both
`IntegralDeterminantData.ofBasis` of the reindexed `canBasis`), so the identity
`ActualRRTraceAdjunctionIdentity` is equivalent to, at each place w,

  log FN_datum(w) − log QW(w) = Σ_{j ∈ E(ℂ_w)} log(‖·‖_{Green ω}/‖·‖_{res ω})(j),

`ActualRRTraceAdjunctionFrameIdentity`. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.Calculus
open scoped Classical BigOperators TensorProduct nonZeroDivisors
local macro "traceInterLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "traceInterGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "traceInterEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler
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
local notation "Prime" => (traceInterLines% actualRRPrime) C₀
local notation "Divisor" => (traceInterLines% actualRRDivisor) C₀
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
local notation "I" => actualRRIntersection C₀ hregular hdim hSmooth P A hConnected
local notation "κ" => actualRRPrimeIntersectionKernel C₀ hregular hdim hSmooth P A hConnected
local notation "deg" => (traceInterEuler% actualRRPrimeGenericDegree) C₀ hregular hdim

variable (omega_rel : ((traceInterLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (traceInterLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim
    omega_rel ≅ omegaAdj C)
  (p : ((traceInterLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (traceInterLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (traceInterLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "hS" => arithmeticSerreTarget_locallyRankOne C (immersionIdealSheaf (E).ι) (E).cartier
local notation "Lω" => (traceInterLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "hLω" => (traceInterLines% actualRRDivisorSheaf_locallyRankOne) C₀ hregular hdim omega_rel
local notation "Pp" => (traceInterLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (traceInterLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "T" => sheafTensor Lω Pp
local notation "hT" => sheafTensor_locallyRankOne Lω Pp hLω hPp
local notation "e" => actualRRHorizontalSerreWordPositiveIso C hregular hdim p hp omega_rel eOmega
local notation "dω" => fun (w : InfinitePlace K) => (traceInterGreen% actualRRFiniteSheafListPointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
    omega_rel.1 omega_rel.1.support.toList
local notation "dP" => fun (w : InfinitePlace K) => (traceInterGreen% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p
local notation "dT" => fun (w : InfinitePlace K) (q : ComplexRationalPoint C₀ w.embedding) => (traceInterGreen% actualRRTensorPointGreenDatum)
  C₀ w.embedding Lω Pp hLω hPp q (dω w q) (dP w q)
local notation "dScale" => fun (w : InfinitePlace K) => actualRRDatumExpScale C₀ T w.embedding (omega_rel.2 w) (dT w)

attribute [local instance] coordinateAlgebra
local instance traceFrameGenericField : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance traceFrameGenericFinite : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E

/-- The per-place frame identity: datum frame norm over the trace (residue) frame
norm is the product of the pointwise ω-metric ratios over E(ℂ_w). -/
def ActualRRTraceAdjunctionFrameIdentity (w : InfinitePlace K) : Prop :=
  Real.log (actualRRDatumRestrictionFrameNorm C₀ E S hS w.embedding
      (actualRRDatumPullback C₀ e w.embedding (dScale w))) -
    Real.log (frrResidueFrameNorm C E w.embedding hSmooth (P w) (A w) (hConnected w)) =
  (letI : Fintype (actualHorizontalResidueSupportIndex C E w.embedding) := Fintype.ofFinite _
    ∑ j : actualHorizontalResidueSupportIndex C E w.embedding,
      actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
        omega_rel eOmega p hp w j)

/-- The lattices of the trace line and the datum line coincide. -/
theorem actualRRTraceResidueLattice_eq_canonical :
    (originalAdjunctionDualQuotientDet C E * (originalSupportedUnitDetData C₀ E).lattice⁻¹) =
      originalSupportedNormLineCanonicalLattice C₀ E S hS := rfl

/-- **A3 reduction**: the per-place frame identities give the A3 metric identity. -/
theorem actualRRTraceAdjunctionIdentity_of_frame
    (hframe : ∀ w : InfinitePlace K, ActualRRTraceAdjunctionFrameIdentity C hregular hdim hSmooth
      P A hConnected omega_rel eOmega p hp w) :
    ActualRRTraceAdjunctionIdentity C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp := by
  unfold ActualRRTraceAdjunctionIdentity actualRRCanonicalDatumRestrictionDegree
    actualRRDatumRestrictionDegree actualRRTraceAdjunctionDefect
  change -Real.log ((FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
      (originalAdjunctionDualQuotientDet C E * (originalSupportedUnitDetData C₀ E).lattice⁻¹) :
        FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (Real.log (frrResidueFrameNorm C E w.embedding hSmooth (P w) (A w) (hConnected w)) -
          Real.log (actualRRRestrictionUnitFrameNorm C₀ E w.embedding)) = _
  rw [actualRRTraceResidueLattice_eq_canonical]
  have key : ∀ w : InfinitePlace K, (w.mult : ℝ) *
      (Real.log (frrResidueFrameNorm C E w.embedding hSmooth (P w) (A w) (hConnected w)) -
        Real.log (actualRRRestrictionUnitFrameNorm C₀ E w.embedding)) =
      (w.mult : ℝ) * (Real.log (actualRRDatumRestrictionFrameNorm C₀ E S hS w.embedding
          (actualRRDatumPullback C₀ e w.embedding (dScale w))) -
        Real.log (actualRRRestrictionUnitFrameNorm C₀ E w.embedding)) -
      (w.mult : ℝ) *
        (letI : Fintype (actualHorizontalResidueSupportIndex C E w.embedding) := Fintype.ofFinite _
        ∑ j : actualHorizontalResidueSupportIndex C E w.embedding,
          actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
            omega_rel eOmega p hp w j) := by
    intro w
    have h := hframe w
    unfold ActualRRTraceAdjunctionFrameIdentity at h
    rw [← h]
    ring
  rw [Finset.sum_congr rfl (fun w _ => key w), Finset.sum_sub_distrib]
  unfold ActualBoundaryFlag.latticeNorm
  ring

end ArithCoh.Faltings.RiemannRochConstruction
