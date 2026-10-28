import FaltingsRRHorizontalAdjunctionProductFormula
import FaltingsRRHorizontalFixedWordRestrictionDegree
import FaltingsRRHorizontalDatumScaleDegree
import FaltingsOriginalSupportedQuotientRank
import FaltingsActualNativeSignedEuler

/-! SOURCE-ONLY ASSEMBLY / UNCOMPILED. The original SI residue restriction
line is the actual canonical-word/positive-prime tensor metric pulled through
its original arithmetic iso. Its degree is evaluated by the existing actual
iso, tensor, finite-word and exponential-scaling applications. No metric,
restriction-degree, b_E, intersection, or isometry equation is a parameter.
The upstream tensor and canonical-residue determinant owners remain source
dependencies, not accepted proofs. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus
open scoped Classical BigOperators TensorProduct nonZeroDivisors
local macro "canonRestrictionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "canonRestrictionGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "canonRestrictionEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The canonical restriction rank is the original finite-flat unit rank.
This is the already proved generic H0 equivalence, not a degree definition. -/
theorem originalSupportedCanonical_rank_eq_unit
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
local notation "Prime" => (canonRestrictionLines% actualRRPrime) C₀
local notation "Divisor" => (canonRestrictionLines% actualRRDivisor) C₀
local notation "One" => SheafOfModules.unit C.X.ringCatSheaf
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
local notation "I" => actualRRIntersection C₀ hregular hdim hSmooth P A hConnected
local notation "κ" => actualRRPrimeIntersectionKernel C₀ hregular hdim hSmooth P A hConnected
local notation "deg" => (canonRestrictionEuler% actualRRPrimeGenericDegree) C₀ hregular hdim

/-- Literal evaluation of the existing I04 finite/infinite constructor. -/
theorem actualRRSinglePrime_pair (p : Prime) (z : ℤ) (D : Divisor) :
    (I).pair (includeFinite Prime (InfinitePlace K) (Finsupp.single p z)) D =
      (z : ℝ) * (D.1.sum (fun q n => (n : ℝ) * κ p q) + deg p * archFibreMass D.2) := by
  change finiteKernelPair κ (Finsupp.single p z) D.1 +
      finiteGenericDegree deg (Finsupp.single p z) * archFibreMass D.2 +
      finiteGenericDegree deg D.1 * archFibreMass 0 = _
  simp only [finiteKernelPair, finiteGenericDegree, Finsupp.sum_single_index,
    Int.cast_zero, zero_mul, archFibreMass, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero]
  ring

variable (omega_rel : ((canonRestrictionLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve)))
  (eOmega : (canonRestrictionLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (p : ((canonRestrictionLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (canonRestrictionLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (canonRestrictionLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "hS" => arithmeticSerreTarget_locallyRankOne C _ (E).cartier
local notation "Lω" => (canonRestrictionLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "hLω" => (canonRestrictionLines% actualRRDivisorSheaf_locallyRankOne) C₀ hregular hdim omega_rel
local notation "Pp" => (canonRestrictionLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (canonRestrictionLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "T" => sheafTensor Lω Pp
local notation "hT" => sheafTensor_locallyRankOne Lω Pp hLω hPp
local notation "e" => actualRRHorizontalSerreWordPositiveIso C hregular hdim p hp omega_rel eOmega
local notation "dω" => fun w => (canonRestrictionGreen% actualRRFiniteSheafListPointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w)
    omega_rel.1 omega_rel.1.support.toList
local notation "dP" => fun w => (canonRestrictionGreen% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) p
local notation "dT" => fun w q => (canonRestrictionGreen% actualRRTensorPointGreenDatum)
  C₀ w.embedding Lω Pp hLω hPp q (dω w q) (dP w q)
local notation "dScale" => fun w => actualRRDatumExpScale C₀ T w.embedding (omega_rel.2 w) (dT w)

/-- The actual canonical SI norm line is exactly the stored datum through
its original sheaf iso, with the same arithmetic numerator/unit lattices. -/
theorem actualRRCanonicalResidueRestrictionLine_degree_datum :
    (actualRRCanonicalResidueRestrictionLine C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp).arakelovDegree =
      actualRRDatumRestrictionDegree C₀ E S hS
        (fun w => actualRRDatumPullback C₀ e w.embedding (dScale w)) := by
  change -Real.log (ActualBoundaryFlag.latticeNorm
      (originalSupportedNormLineCanonicalLattice C₀ E S hS)) -
      (∑ w : InfinitePlace K, (w.mult : ℝ) *
        (Real.log (actualRRHorizontalCanonicalResidueFrameNorm C hregular hdim hSmooth
          w (P w) (A w) (hConnected w) p hp omega_rel eOmega) -
        Real.log (actualRRRestrictionUnitFrameNorm C₀ E w.embedding))) = _
  unfold actualRRDatumRestrictionDegree
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [actualRRHorizontalCanonicalResidueFrameNorm_eq_det]
  rfl

/-- The residue restriction degree is the SAME I04 value on p and p+omega.
The infinite contribution is the actual coefficient scaling times the original
support rank, not an assumed canonical degree. -/
theorem actualRRCanonicalResidueRestrictionLine_degree_intersection :
    (actualRRCanonicalResidueRestrictionLine C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp).arakelovDegree =
      (I).pair (finitePrime Prime (InfinitePlace K) p)
        (finitePrime Prime (InfinitePlace K) p + omega_rel) := by
  rw [actualRRCanonicalResidueRestrictionLine_degree_datum,
    actualRRDatumRestrictionDegree_iso,
    actualRRDatumRestrictionDegree_expScale,
    actualRRDatumRestrictionDegree_tensor]
  rw [actualRRFiniteWordRestrictionDegree_eq_intersection C₀ hregular hdim hSmooth
    P A hConnected p hp omega_rel.1 omega_rel.1.support.toList,
    actualRRPrimitivePositiveRestrictionDegree_eq_intersection C₀ hregular hdim hSmooth
      P A hConnected p hp p]
  have hr : ((originalSupportedCanonicalDetData C₀ E T hT).rank : ℝ) = deg p := by
    rw [originalSupportedCanonical_rank_eq_unit C₀ E T hT,
      (canonRestrictionEuler% actualRRPrimeGenericDegree_eq_original_unitRank) C₀ hregular hdim p hp]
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
  rw [actualRRSinglePrime_pair C hregular hdim hSmooth P A hConnected p 1,
    actualRRSinglePrime_pair C hregular hdim hSmooth P A hConnected p 1]
  simp only [includeFinite, Prod.fst, Prod.snd, Finsupp.sum_single_index,
    Int.cast_one, Int.cast_zero, one_mul, zero_mul, archFibreMass, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [show omega_rel.1.sum (fun q n => (n : ℝ) * κ p q) =
      (omega_rel.1.support.toList.map (fun q => (omega_rel.1 q : ℝ) * κ p q)).sum by
        simp only [Finsupp.sum, Finset.sum_map_toList]]
  ring

include hcanonical in
/-- Final b_E relation, from the actual adjunction scalar product formula
and the SAME canonical SI restriction metric. The genuine presentation is
used only by the original residue metric producer, never a b_E premise. -/
theorem actualRRHorizontalConstant_canonical_intersection :
    2 * actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp +
      (I).pair (finitePrime Prime (InfinitePlace K) p)
        (finitePrime Prime (InfinitePlace K) p + omega_rel) = 0 := by
  rw [← actualRRCanonicalResidueRestrictionLine_degree_intersection]
  exact actualRRHorizontalConstant_canonical_restriction C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical p hp

end ArithCoh.Faltings.RiemannRochConstruction
