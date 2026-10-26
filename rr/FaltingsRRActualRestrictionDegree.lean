import FaltingsRRActualRestrictionGreenFrame
import FaltingsRRActualRestrictionPointEvaluationEquiv
import FaltingsRRActualIntersection
import FaltingsRRActualPrimePositiveCancellation
import RequestProject.Faltings.OriginalSupportedQuotientHaarDeterminant
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Pi

/-! SOURCE ONLY. Actual canonical section and its retained restriction-frame
matrices. No map, metric, section, or degree equation is an input.
The final restricted norm/intersection theorem is not claimed by this file. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical BigOperators TensorProduct nonZeroDivisors
local macro "restrictionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "restrictionCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "restrictionGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (restrictionLines% actualRRPrime) C
local notation "One" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Pq[" q "]" => (restrictionLines% actualRRPrimePositive) C hregular hdim q

/-- The singleton word retains BOTH unit factors from the original power/list
recursions. This is equality transport only, not a new divisor-line iso. -/
private def actualRRPrimeSingletonWordIso (q : Prime) :
    (restrictionLines% actualRRDivisorSheaf) C hregular hdim
        (finitePrime Prime (InfinitePlace K) q) ≅
      sheafTensor (sheafTensor Pq[q] One) One :=
  eqToIso (by
    simp [restrictionLines% actualRRDivisorSheaf,
      restrictionLines% actualRRFiniteSheafList,
      restrictionLines% actualRRIntegerPrimeSheaf,
      restrictionLines% actualRRPrimePower, finitePrime, includeFinite])

/-- The canonical positive section is the ORIGINAL insertion arrow after the
already proved positive cancellation, then the exact singleton-word unit map. -/
private def actualRRPrimeSingletonCanonicalSection (q : Prime) :
    One ⟶ (restrictionLines% actualRRDivisorSheaf) C hregular hdim
      (finitePrime Prime (InfinitePlace K) q) :=
  ((restrictionCancel% actualRRPositiveCancellation) C hregular hdim q
      One (locallyRankOne_unit C.X)).inv ≫
    (insertionSequence ((restrictionLines% actualRRPrimeImmersion) C q)
      (sheafTensor Pq[q] One)).f ≫
    (sheafTensorRightUnitIso (sheafTensor Pq[q] One)).inv ≫
    (actualRRPrimeSingletonWordIso C hregular hdim q).inv

/-- The actual H0 map on the horizontal restriction, retaining the original
pullback-unit map and the section above. It is not a chosen generic map. -/
private def actualRRHorizontalRestrictionSectionH0
    (p q : Prime) (hp : (C.f p.1).asIdeal = ⊥) :
    let E := (restrictionLines% actualRRHorizontalCartier) C hregular hdim p hp
    let N := (restrictionLines% actualRRDivisorSheaf) C hregular hdim
      (finitePrime Prime (InfinitePlace K) q)
    HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0 →ₗ[𝓞 K]
      HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0 := by
  let E := (restrictionLines% actualRRHorizontalCartier) C hregular hdim p hp
  exact cohomologyLinearMap (baseHom (E.ι ≫ C.f))
    ((pullbackUnitIso E.ι).inv ≫ (Scheme.Modules.pullback E.ι).map
      (actualRRPrimeSingletonCanonicalSection C hregular hdim q)) 0

/-- The literal finite cokernel whose local pieces must be identified by the
existing Cartier restriction-cokernel maps. No cardinality is assumed. -/
private def actualRRHorizontalRestrictionSectionCokernel
    (p q : Prime) (hp : (C.f p.1).asIdeal = ⊥) :=
  let E := (restrictionLines% actualRRHorizontalCartier) C hregular hdim p hp
  let N := (restrictionLines% actualRRDivisorSheaf) C hregular hdim
    (finitePrime Prime (InfinitePlace K) q)
  (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) ⧸
    LinearMap.range (actualRRHorizontalRestrictionSectionH0 C hregular hdim p q hp)

section Gram
variable (E : RelEffCartierDivisor C.f) [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E
local instance : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
  Fintype.ofFinite _
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth One)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth One)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (D : (restrictionLines% actualRRDivisor) C)

/-- The matrix of the SAME numerator frame evaluated at the SAME support
points, in the coordinates already stored by the signed Green metric. -/
private def actualRRRestrictionCanonicalEvaluationMatrix :
    letI : Algebra K ℂ := σ.toAlgebra
    Matrix (primeHorizontalPointIndex K (primeHorizontalGenericField C E))
      (Fin (originalSupportedCanonicalDetData C E
        ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
        ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)).rank) ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  let N := (restrictionLines% actualRRDivisorSheaf) C hregular hdim D
  let hN := (restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D
  let b := originalSupportedCanonicalPointBasis C E N hN σ
  exact fun j k =>
    let d := (restrictionGreen% actualRRFiniteSheafListPointGreenDatum)
      C hregular hdim σ hSmooth P A hConnected D.1 D.1.support.toList
      (primeHorizontalOriginalPoint C E σ j)
    d.coordinate (actualRRRestrictionPointEvaluation C E σ N j (b k)) /
      (d.coefficient : ℂ)

/-- Literal Gram readback at finite divisor metric t = 0. No matrix identity
is supplied as a hypothesis; it follows entrywise from the existing core. -/
private theorem actualRRRestrictionCanonicalFrameGram_eq_matrix :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
      Fintype.ofFinite _
    let B := actualRRRestrictionCanonicalEvaluationMatrix
      C hregular hdim E σ hSmooth P A hConnected D
    actualRRRestrictionCanonicalFrameGram
      C E σ hregular hdim hSmooth P A hConnected D 0 = B.conjTranspose * B := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  dsimp only
  ext k l
  simp only [actualRRRestrictionCanonicalFrameGram, neg_mul, zero_mul, neg_zero,
    Real.exp_zero, Complex.ofReal_one, one_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro j hj
  change inner ℂ
      ((actualRRRestrictionCanonicalEvaluationMatrix
        C hregular hdim E σ hSmooth P A hConnected D) j k)
      ((actualRRRestrictionCanonicalEvaluationMatrix
        C hregular hdim E σ hSmooth P A hConnected D) j l) = _
  exact RCLike.inner_apply' _ _

/-- Scalar coordinates of the actual finite metric, on the same original total
point evaluation. The only scaling is the coefficient already in that metric. -/
def actualRRRestrictionFiniteMetricEvaluationEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D))) 0 ≃ₗ[ℂ]
      (primeHorizontalPointIndex K (primeHorizontalGenericField C E) → ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let N := (restrictionLines% actualRRDivisorSheaf) C hregular hdim D
  exact (actualRRRestrictionPointEvaluationEquiv C E σ N).trans
    (LinearEquiv.piCongrRight (fun j =>
      let d := (restrictionGreen% actualRRFiniteSheafListPointGreenDatum)
        C hregular hdim σ hSmooth P A hConnected D.1 D.1.support.toList
        (primeHorizontalOriginalPoint C E σ j)
      d.coordinate.trans (LinearEquiv.smulOfNeZero ℂ ℂ
        (d.coefficient : ℂ)⁻¹
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt d.coefficient_pos))))))

private theorem actualRRRestrictionCanonical_rank_card :
    (originalSupportedCanonicalDetData C E
      ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
      ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)).rank =
      Fintype.card (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  let b := originalSupportedCanonicalPointBasis C E
    ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
    ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D) σ
  simpa using (Module.finrank_eq_card_basis (b.map
    (actualRRRestrictionFiniteMetricEvaluationEquiv C hregular hdim E σ
      hSmooth P A hConnected D))).symm

/-- The row order is EXACTLY the original support order Fintype.equivFin;
the canonical numerator columns are not changed. -/
def actualRRRestrictionCanonicalPointIndexEquiv :
    Fin (originalSupportedCanonicalDetData C E
      ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
      ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)).rank ≃
      primeHorizontalPointIndex K (primeHorizontalGenericField C E) := by
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  exact (finCongr (actualRRRestrictionCanonical_rank_card C hregular hdim E σ
    hSmooth P A hConnected D)).trans (Fintype.equivFin _).symm

/-- Square matrix of the SAME original canonical frame. No alternative basis
of its domain is chosen. The target rows retain the original support order. -/
def actualRRRestrictionCanonicalMetricMatrix :
    Matrix
      (Fin (originalSupportedCanonicalDetData C E
        ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
        ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)).rank)
      (Fin (originalSupportedCanonicalDetData C E
        ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
        ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)).rank) ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  let N := (restrictionLines% actualRRDivisorSheaf) C hregular hdim D
  let hN := (restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D
  let e := actualRRRestrictionCanonicalPointIndexEquiv C hregular hdim E σ
    hSmooth P A hConnected D
  exact LinearMap.toMatrix (originalSupportedCanonicalPointBasis C E N hN σ)
    ((Pi.basisFun ℂ _).reindex e.symm)
    (actualRRRestrictionFiniteMetricEvaluationEquiv C hregular hdim E σ
      hSmooth P A hConnected D).toLinearMap

private theorem actualRRRestrictionCanonicalMetricMatrix_apply (i k) :
    actualRRRestrictionCanonicalMetricMatrix C hregular hdim E σ hSmooth P A hConnected D i k =
      actualRRRestrictionCanonicalEvaluationMatrix C hregular hdim E σ hSmooth P A hConnected D
        (actualRRRestrictionCanonicalPointIndexEquiv C hregular hdim E σ
          hSmooth P A hConnected D i) k := by
  simp only [actualRRRestrictionCanonicalMetricMatrix, LinearMap.toMatrix_apply,
    Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm,
    actualRRRestrictionFiniteMetricEvaluationEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_apply, actualRRRestrictionPointEvaluationEquiv_apply,
    actualRRRestrictionCanonicalEvaluationMatrix, LinearEquiv.smulOfNeZero_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Exact determinant metric transformation for the retained numerator frame. -/
theorem actualRRRestrictionCanonicalFrameNorm_eq_det :
    actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected D 0 =
      ‖(actualRRRestrictionCanonicalMetricMatrix C hregular hdim E σ
        hSmooth P A hConnected D).det‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  let B := actualRRRestrictionCanonicalMetricMatrix C hregular hdim E σ
    hSmooth P A hConnected D
  let e := actualRRRestrictionCanonicalPointIndexEquiv C hregular hdim E σ
    hSmooth P A hConnected D
  have hG : actualRRRestrictionCanonicalFrameGram C E σ hregular hdim
      hSmooth P A hConnected D 0 = B.conjTranspose * B := by
    rw [actualRRRestrictionCanonicalFrameGram_eq_matrix]
    ext k l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [B, actualRRRestrictionCanonicalMetricMatrix_apply]
    exact (Equiv.sum_comp e (fun j =>
      star (actualRRRestrictionCanonicalEvaluationMatrix C hregular hdim E σ
        hSmooth P A hConnected D j k) *
      actualRRRestrictionCanonicalEvaluationMatrix C hregular hdim E σ
        hSmooth P A hConnected D j l)).symm
  change Real.sqrt (Matrix.det _).re = _
  rw [hG, Matrix.det_mul, Matrix.det_conjTranspose]
  change Real.sqrt ((star (Matrix.det B) * Matrix.det B).re) = ‖Matrix.det B‖
  rw [Complex.conj_mul', Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

theorem actualRRRestrictionCanonicalMetricMatrix_det_ne_zero :
    (actualRRRestrictionCanonicalMetricMatrix C hregular hdim E σ
      hSmooth P A hConnected D).det ≠ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) :=
    Fintype.ofFinite _
  exact (LinearEquiv.isUnit_det
    (actualRRRestrictionFiniteMetricEvaluationEquiv C hregular hdim E σ hSmooth P A hConnected D)
    (originalSupportedCanonicalPointBasis C E
      ((restrictionLines% actualRRDivisorSheaf) C hregular hdim D)
      ((restrictionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D) σ)
    ((Pi.basisFun ℂ _).reindex
      (actualRRRestrictionCanonicalPointIndexEquiv C hregular hdim E σ
        hSmooth P A hConnected D).symm)).ne_zero

theorem actualRRRestrictionCanonicalFrameNorm_pos :
    0 < actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected D 0 := by
  rw [actualRRRestrictionCanonicalFrameNorm_eq_det]
  exact norm_pos_iff.mpr (actualRRRestrictionCanonicalMetricMatrix_det_ne_zero
    C hregular hdim E σ hSmooth P A hConnected D)

/-- The SAME unit denominator's original two pullback-unit coordinates. -/
def actualRRRestrictionUnitMetricEvaluationEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ One)) 0 ≃ₗ[ℂ]
      (primeHorizontalPointIndex K (primeHorizontalGenericField C E) → ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  exact (actualRRRestrictionPointEvaluationEquiv C E σ One).trans
    (LinearEquiv.piCongrRight fun j =>
      ((restrictionGreen% actualRRUnitPointGreenDatum) C σ
        (primeHorizontalOriginalPoint C E σ j)).coordinate)

private theorem actualRRRestrictionUnit_rank_card :
    (originalSupportedUnitDetData C E).rank =
      Fintype.card (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := Fintype.ofFinite _
  simpa using (Module.finrank_eq_card_basis
    ((originalSupportedUnitPointBasis C E σ).map
      (actualRRRestrictionUnitMetricEvaluationEquiv C E σ))).symm

def actualRRRestrictionUnitPointIndexEquiv :
    Fin (originalSupportedUnitDetData C E).rank ≃
      primeHorizontalPointIndex K (primeHorizontalGenericField C E) := by
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := Fintype.ofFinite _
  exact (finCongr (actualRRRestrictionUnit_rank_card C E σ)).trans (Fintype.equivFin _).symm

def actualRRRestrictionUnitMetricMatrix :
    Matrix (Fin (originalSupportedUnitDetData C E).rank)
      (Fin (originalSupportedUnitDetData C E).rank) ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := Fintype.ofFinite _
  exact LinearMap.toMatrix (originalSupportedUnitPointBasis C E σ)
    ((Pi.basisFun ℂ _).reindex (actualRRRestrictionUnitPointIndexEquiv C E σ).symm)
    (actualRRRestrictionUnitMetricEvaluationEquiv C E σ).toLinearMap

/-- Unit denominator transformation; its actual frame determinant is NOT set to 1. -/
theorem actualRRRestrictionUnitFrameNorm_eq_det :
    actualRRRestrictionUnitFrameNorm C E σ =
      ‖(actualRRRestrictionUnitMetricMatrix C E σ).det‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := Fintype.ofFinite _
  let B := actualRRRestrictionUnitMetricMatrix C E σ
  let e := actualRRRestrictionUnitPointIndexEquiv C E σ
  have hG : actualRRRestrictionUnitFrameGram C E σ = B.conjTranspose * B := by
    ext k l
    simp only [actualRRRestrictionUnitFrameGram, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change (∑ j, inner ℂ
      (((restrictionGreen% actualRRUnitPointGreenDatum) C σ
        (primeHorizontalOriginalPoint C E σ j)).coordinate
        (actualRRRestrictionPointEvaluation C E σ One j (originalSupportedUnitPointBasis C E σ k)))
      (((restrictionGreen% actualRRUnitPointGreenDatum) C σ
        (primeHorizontalOriginalPoint C E σ j)).coordinate
        (actualRRRestrictionPointEvaluation C E σ One j (originalSupportedUnitPointBasis C E σ l)))) = _
    simp_rw [RCLike.inner_apply']
    simpa only [B, actualRRRestrictionUnitMetricMatrix, LinearMap.toMatrix_apply,
      Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm,
      actualRRRestrictionUnitMetricEvaluationEquiv, LinearEquiv.trans_apply,
      LinearEquiv.piCongrRight_apply, actualRRRestrictionPointEvaluationEquiv_apply] using
      (Equiv.sum_comp e (fun j => star
        (((restrictionGreen% actualRRUnitPointGreenDatum) C σ
          (primeHorizontalOriginalPoint C E σ j)).coordinate
          (actualRRRestrictionPointEvaluation C E σ One j (originalSupportedUnitPointBasis C E σ k))) *
        (((restrictionGreen% actualRRUnitPointGreenDatum) C σ
          (primeHorizontalOriginalPoint C E σ j)).coordinate
          (actualRRRestrictionPointEvaluation C E σ One j (originalSupportedUnitPointBasis C E σ l))))).symm
  change Real.sqrt (Matrix.det _).re = _
  rw [hG, Matrix.det_mul, Matrix.det_conjTranspose]
  change Real.sqrt ((star (Matrix.det B) * Matrix.det B).re) = ‖Matrix.det B‖
  rw [Complex.conj_mul', Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

theorem actualRRRestrictionUnitFrameNorm_pos :
    0 < actualRRRestrictionUnitFrameNorm C E σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C E)) := Fintype.ofFinite _
  rw [actualRRRestrictionUnitFrameNorm_eq_det]
  apply norm_pos_iff.mpr
  exact (LinearEquiv.isUnit_det (actualRRRestrictionUnitMetricEvaluationEquiv C E σ)
    (originalSupportedUnitPointBasis C E σ)
    ((Pi.basisFun ℂ _).reindex (actualRRRestrictionUnitPointIndexEquiv C E σ).symm)).ne_zero

/-- The exact original norm-line logarithm, in the two retained metric matrices. -/
theorem actualRRRestrictionNormLogScale_eq_det_ratio :
    actualRRRestrictionNormLogScale C E σ hregular hdim hSmooth P A hConnected D 0 =
      Real.log ‖(actualRRRestrictionCanonicalMetricMatrix C hregular hdim E σ
        hSmooth P A hConnected D).det‖ -
      Real.log ‖(actualRRRestrictionUnitMetricMatrix C E σ).det‖ := by
  rw [actualRRRestrictionNormLogScale, actualRRRestrictionCanonicalFrameNorm_eq_det,
    actualRRRestrictionUnitFrameNorm_eq_det]

end Gram
end ArithCoh.Faltings.RiemannRochConstruction
