import FaltingsRRHorizontalAdjunctionProductFormulaTrace
import FaltingsRRActualOriginalOmegaPointMetric
import FaltingsRRHorizontalFixedWordRestrictionDegree
import FaltingsRRHorizontalDatumScaleDegree
import FaltingsRRHorizontalNormTensorDegree
import FaltingsRRHorizontalRestrictionIsoDegree
import FaltingsRRActualCanonicalResidueCarrier
import FaltingsOriginalSupportedQuotientRank
import FaltingsActualNativeSignedEuler

/-! Phase A3 (line-bundle κ_ω), horizontal side.

* `actualRRCanonicalDatumRestrictionDegree`: the degree of the datum line on the
  Serre target S = ω ⊗ O(E) restricted to E, with metric
  (Green metric of O(omega_rel), through eOmega) ⊗ (Green metric of O(E)), pulled
  through the actual Serre-word iso. Its value is `I.pair E (E + omega_rel)`
  (`actualRRCanonicalDatumRestrictionDegree_intersection`), with no `hcanonical`.
* `actualRROmegaGreenResidueLogRatio w j`: the log of the POINTWISE ratio of two
  metrics on the same complex line ω at the support point j of E:
  the Green metric of O(omega_rel) (through eOmega, including the infinite part
  exp(omega_rel.2 w)) over the Green-residue ω metric
  `OriginalOmegaPointMetric.actualOriginalOmegaPointCore`.
  The ratio of two Hermitian metrics on a complex line does not depend on the
  vector; we evaluate it at the Green coordinate unit.
* `actualRRTraceAdjunctionDefect` δ(E) := Σ_w mult_w Σ_j (that log ratio).
* `ActualRRTraceAdjunctionIdentity`: the A3 metric identity
  deg(trace restriction line) = datum degree + δ(E).
* `actualRRHorizontalConstant_trace_intersection`: from it and the trace product
  formula, 2 b_E + I.pair E E + (I.pair E omega_rel + δ(E)) = 0. -/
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

/-- The canonical restriction rank is the original finite-flat unit rank
(copy of the unbuilt `originalSupportedCanonical_rank_eq_unit`). -/
theorem traceRRSupportedCanonical_rank_eq_unit
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalSupportedCanonicalDetData C E N hN).rank =
      (originalSupportedUnitDetData C E).rank := by
  calc
    _ = Module.finrank K (K ⊗[𝓞 K]
        HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
      simpa only [Fintype.card_fin] using
        (Module.finrank_eq_card_basis (originalSupportedCanonicalDetData C E N hN).basis).symm
    _ = originalHRRank C (restrictQuot E.ι N) 0 :=
      (LinearEquiv.baseChange (𝓞 K) K _ _ (originalSupportedQuotientEquiv C E N)).finrank_eq.symm
    _ = _ := originalSupportedQuotientRank_eq_unit C E N hN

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

/-- Literal evaluation of the I04 finite/infinite constructor (copy of the
unbuilt `actualRRSinglePrime_pair`). -/
theorem traceRRSinglePrime_pair (p : Prime) (z : ℤ) (D : Divisor) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z)) D =
      (z : ℝ) * (D.1.sum (fun q n => (n : ℝ) * κ p q) + deg p * archFibreMass D.2) := by
  change finiteKernelPair κ (Finsupp.single p z) D.1 +
      finiteGenericDegree deg (Finsupp.single p z) * archFibreMass D.2 +
      finiteGenericDegree deg D.1 * archFibreMass 0 = _
  simp only [finiteKernelPair, finiteGenericDegree, Finsupp.sum_single_index,
    Int.cast_zero, zero_mul, archFibreMass, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero]
  ring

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

/-- The datum restriction degree of S|E: the Green metric of O(omega_rel) (through
eOmega, with its infinite part) tensor the Green metric of O(E), through the
actual Serre-word iso e : S ≅ Lω ⊗ O(E). -/
def actualRRCanonicalDatumRestrictionDegree : ℝ :=
  actualRRDatumRestrictionDegree C₀ E S hS
    (fun (w : InfinitePlace K) => actualRRDatumPullback C₀ e w.embedding (dScale w))

/-- The datum restriction degree is I.pair E (E + omega_rel), with no canonical
presentation input (the old proof body, rerouted off the hcanonical line). -/
theorem actualRRCanonicalDatumRestrictionDegree_intersection :
    actualRRCanonicalDatumRestrictionDegree C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp =
      (I).pair (finitePrime Prime (InfinitePlace K) p)
        (finitePrime Prime (InfinitePlace K) p + omega_rel) := by
  unfold actualRRCanonicalDatumRestrictionDegree
  rw [actualRRDatumRestrictionDegree_iso C₀ E S T hS hT e,
    actualRRDatumRestrictionDegree_expScale,
    actualRRDatumRestrictionDegree_tensor]
  have hword : actualRRDatumRestrictionDegree C₀ E Lω hLω dω =
      (omega_rel.1.support.toList.map (fun q => (omega_rel.1 q : ℝ) * κ p q)).sum :=
    actualRRFiniteWordRestrictionDegree_eq_intersection C₀ hregular hdim hSmooth
      P A hConnected p hp omega_rel.1 omega_rel.1.support.toList
  have hpos : actualRRDatumRestrictionDegree C₀ E Pp hPp dP = κ p p :=
    actualRRPrimitivePositiveRestrictionDegree_eq_intersection C₀ hregular hdim hSmooth
      P A hConnected p hp p
  rw [hword, hpos]
  have hr : ((originalSupportedCanonicalDetData C₀ E T hT).rank : ℝ) = deg p := by
    rw [traceRRSupportedCanonical_rank_eq_unit C₀ E T hT,
      (traceInterEuler% actualRRPrimeGenericDegree_eq_original_unitRank) C₀ hregular hdim p hp]
  simp_rw [hr]
  have hs : (∑ w : InfinitePlace K, (w.mult : ℝ) * (deg p * omega_rel.2 w)) =
      deg p * archFibreMass omega_rel.2 := by
    unfold archFibreMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hs, (I).add_right]
  change _ = (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p 1))
      (includeFinite Prime (InfinitePlace K) (Finsupp.single p 1)) +
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p 1)) omega_rel
  rw [traceRRSinglePrime_pair C hregular hdim hSmooth P A hConnected p 1,
    traceRRSinglePrime_pair C hregular hdim hSmooth P A hConnected p 1]
  simp only [includeFinite, Finsupp.sum_single_index,
    Int.cast_one, Int.cast_zero, one_mul, zero_mul, archFibreMass, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [show omega_rel.1.sum (fun q n => (n : ℝ) * κ p q) =
      (omega_rel.1.support.toList.map (fun q => (omega_rel.1 q : ℝ) * κ p q)).sum by
        simp only [Finsupp.sum, Finset.sum_map_toList]]
  ring

attribute [local instance] coordinateAlgebra
local instance traceInterGenericField : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance traceInterGenericFinite : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance traceInterGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- Pointwise log ratio, at the support point j of E over the place w, of the two
Hermitian metrics on the SAME complex line ω_j:
the Green metric of O(omega_rel) transported by eOmega (weight
exp(omega_rel.2 w) · Green coefficient), over the Green-residue ω metric
`actualOriginalOmegaPointCore`. It is evaluated at the Green coordinate unit;
the ratio of two Hermitian metrics on a line is the same at every nonzero vector. -/
def actualRROmegaGreenResidueLogRatio (w : InfinitePlace K)
    (j : actualHorizontalResidueSupportIndex C E w.embedding) : ℝ :=
  let q : ComplexRationalPoint C₀ w.embedding := actualHorizontalResidueSupportPoint C E w.embedding j
  let d := (dω w) q
  let u : GeometricComplexPointFibre
      ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj Lω) q.val :=
    ((traceInterGreen% ActualRRPointGreenDatum.coordinate) d).symm 1
  let eq : GeometricComplexPointFibre
      ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj Lω) q.val ≃ₗ[ℂ]
      GeometricComplexPointFibre (complexLine C₀ w.embedding (omegaAdj C)) q.val :=
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback q.val).mapIso
        ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).mapIso eOmega))).toLinearEquiv
  Real.log (coreNorm (geometricFibreWeightedHermitianCore
      ((Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).obj Lω) q.val
      ((traceInterGreen% ActualRRPointGreenDatum.coordinate) d)
      (Real.exp (omega_rel.2 w) * (traceInterGreen% ActualRRPointGreenDatum.coefficient) d)
      (mul_pos (Real.exp_pos _) ((traceInterGreen% ActualRRPointGreenDatum.coefficient_pos) d))) u) -
    Real.log (coreNorm (OriginalOmegaPointMetric.actualOriginalOmegaPointCore C E w.embedding hSmooth j
      (P w) (A w) (hConnected w)) (eq u))

/-- δ(E) := Σ_w mult_w Σ_{x ∈ E(ℂ_w)} log(‖·‖_{Green, O(omega_rel) via eOmega} / ‖·‖_{residue ω})(x). -/
def actualRRTraceAdjunctionDefect : ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) *
    (letI : Fintype (actualHorizontalResidueSupportIndex C E w.embedding) := Fintype.ofFinite _
    ∑ j : actualHorizontalResidueSupportIndex C E w.embedding,
      actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
        omega_rel eOmega p hp w j)

/-- **A3 metric identity** (statement): the trace (residue) restriction line has
the degree of the Green datum line plus the pointwise ω-metric defect δ(E). -/
def ActualRRTraceAdjunctionIdentity : Prop :=
  (actualRRTraceResidueRestrictionLine C hregular hdim hSmooth P A hConnected p hp).arakelovDegree =
    actualRRCanonicalDatumRestrictionDegree C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp +
    actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp

/-- A3 identity in intersection form. -/
theorem actualRRTraceResidueRestrictionLine_degree_intersection
    (hA3 : ActualRRTraceAdjunctionIdentity C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp) :
    (actualRRTraceResidueRestrictionLine C hregular hdim hSmooth P A hConnected p hp).arakelovDegree =
      (I).pair (finitePrime Prime (InfinitePlace K) p) (finitePrime Prime (InfinitePlace K) p) +
      ((I).pair (finitePrime Prime (InfinitePlace K) p) omega_rel +
        actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp) := by
  rw [hA3, actualRRCanonicalDatumRestrictionDegree_intersection, (I).add_right]
  ring

/-- **New horizontal step**: 2 b_E + I.pair E E + κω(E) = 0, κω(E) = I.pair E ω + δ(E). -/
theorem actualRRHorizontalConstant_trace_intersection
    (hA3 : ActualRRTraceAdjunctionIdentity C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp) :
    2 * actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp +
      (I).pair (finitePrime Prime (InfinitePlace K) p) (finitePrime Prime (InfinitePlace K) p) +
      ((I).pair (finitePrime Prime (InfinitePlace K) p) omega_rel +
        actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp) =
      0 := by
  have h := actualRRHorizontalConstant_trace_restriction C hregular hdim hSmooth P A hConnected p hp
  rw [actualRRTraceResidueRestrictionLine_degree_intersection C hregular hdim hSmooth P A hConnected
    omega_rel eOmega p hp hA3] at h
  linarith only [h]

end ArithCoh.Faltings.RiemannRochConstruction
