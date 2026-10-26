import FaltingsRRActualRestrictionPointEvaluationEquiv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Pi

/-! SOURCE-ONLY. Small algebraic receiver for the actual support evaluation.
A caller passes its already computed point coordinate datum, not an isometry
or a norm identity. The support map and retained arithmetic frame are fixed.
This covers the exact finite-word and intermediate power/tail coordinates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.SerreLambda
open scoped Classical BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ) (N : C.X.Modules) (hN : LocallyRankOne N)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C E)
local instance : Fintype J := Fintype.ofFinite _
local notation "H" => HR (baseHom (complexFibreMap C σ))
  (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0
local notation "n" => (originalSupportedCanonicalDetData C E N hN).rank
local notation "b" => originalSupportedCanonicalPointBasis C E N hN σ
variable
  (c : ∀ j : J, GeometricComplexPointFibre (complexLine C σ N)
    (primeHorizontalOriginalPoint C E σ j).val ≃ₗ[ℂ] ℂ)
  (w : J → ℝ) (hw : ∀ j, 0 < w j)

/-- These are the actual original evaluations followed by the caller's stored
coordinate/scaling datum; no new evaluation is introduced. -/
def actualRRSupportWeightedEvaluation : H ≃ₗ[ℂ] (J → ℂ) :=
  (actualRRRestrictionPointEvaluationEquiv C E σ N).trans
    (LinearEquiv.piCongrRight fun j => (c j).trans
      (LinearEquiv.smulOfNeZero ℂ ℂ (w j : ℂ)⁻¹
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hw j))))))

@[simp] theorem actualRRSupportWeightedEvaluation_apply (x : H) (j : J) :
    actualRRSupportWeightedEvaluation C E σ N c w hw x j =
      c j (actualRRRestrictionPointEvaluation C E σ N j x) / (w j : ℂ) := by
  simp only [actualRRSupportWeightedEvaluation, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_apply, actualRRRestrictionPointEvaluationEquiv_apply,
    LinearEquiv.smulOfNeZero_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem actualRRSupportFrame_rank_card : n = Fintype.card J := by
  simpa using (Module.finrank_eq_card_basis
    (b.map (actualRRSupportWeightedEvaluation C E σ N c w hw))).symm

/-- The original support order, not a choice of a new arithmetic basis. -/
def actualRRSupportFramePointIndex : Fin n ≃ J :=
  (finCongr (actualRRSupportFrame_rank_card C E σ N hN c w hw)).trans
    (Fintype.equivFin J).symm

def actualRRSupportFrameMetricMatrix : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix b
    ((Pi.basisFun ℂ J).reindex (actualRRSupportFramePointIndex C E σ N hN c w hw).symm)
    (actualRRSupportWeightedEvaluation C E σ N c w hw).toLinearMap

@[simp] theorem actualRRSupportFrameMetricMatrix_apply (i k : Fin n) :
    actualRRSupportFrameMetricMatrix C E σ N hN c w hw i k =
      c (actualRRSupportFramePointIndex C E σ N hN c w hw i)
        (actualRRRestrictionPointEvaluation C E σ N
          (actualRRSupportFramePointIndex C E σ N hN c w hw i) (b k)) /
        (w (actualRRSupportFramePointIndex C E σ N hN c w hw i) : ℂ) := by
  simp only [actualRRSupportFrameMetricMatrix, LinearMap.toMatrix_apply,
    Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm,
    actualRRSupportWeightedEvaluation_apply]

/-- Literal Gram matrix on the retained original numerator basis. -/
def actualRRSupportFrameCoordinateGram : Matrix (Fin n) (Fin n) ℂ := fun k l =>
  ∑ j, inner ℂ
    (c j (actualRRRestrictionPointEvaluation C E σ N j (b k)) / (w j : ℂ))
    (c j (actualRRRestrictionPointEvaluation C E σ N j (b l)) / (w j : ℂ))

theorem actualRRSupportFrameCoordinateGram_eq :
    actualRRSupportFrameCoordinateGram C E σ N hN c w =
      (actualRRSupportFrameMetricMatrix C E σ N hN c w hw).conjTranspose *
        actualRRSupportFrameMetricMatrix C E σ N hN c w hw := by
  ext k l
  simp only [actualRRSupportFrameCoordinateGram, RCLike.inner_apply',
    Matrix.mul_apply, Matrix.conjTranspose_apply, actualRRSupportFrameMetricMatrix_apply]
  exact (Equiv.sum_comp (actualRRSupportFramePointIndex C E σ N hN c w hw)
    (fun j => star
      (c j (actualRRRestrictionPointEvaluation C E σ N j (b k)) / (w j : ℂ)) *
      (c j (actualRRRestrictionPointEvaluation C E σ N j (b l)) / (w j : ℂ)))).symm

/-- Determinant metric readback; this is the same tiny proof for numerator and
unit and does not assume a global norm equation. -/
theorem actualRRSupportFrameCoordinateNorm_eq_det :
    Real.sqrt (actualRRSupportFrameCoordinateGram C E σ N hN c w).det.re =
      ‖(actualRRSupportFrameMetricMatrix C E σ N hN c w hw).det‖ := by
  rw [actualRRSupportFrameCoordinateGram_eq C E σ N hN c w hw,
    Matrix.det_mul, Matrix.det_conjTranspose]
  change Real.sqrt ((star _ * _).re) = _
  rw [Complex.conj_mul', Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

theorem actualRRSupportFrameMetricMatrix_det_ne_zero :
    (actualRRSupportFrameMetricMatrix C E σ N hN c w hw).det ≠ 0 :=
  (LinearEquiv.isUnit_det (actualRRSupportWeightedEvaluation C E σ N c w hw) b
    ((Pi.basisFun ℂ J).reindex (actualRRSupportFramePointIndex C E σ N hN c w hw).symm)).ne_zero

theorem actualRRSupportFrameCoordinateNorm_pos :
    0 < Real.sqrt (actualRRSupportFrameCoordinateGram C E σ N hN c w).det.re := by
  rw [actualRRSupportFrameCoordinateNorm_eq_det C E σ N hN c w hw]
  exact norm_pos_iff.mpr (actualRRSupportFrameMetricMatrix_det_ne_zero C E σ N hN c w hw)
end ArithCoh.Faltings.RiemannRochConstruction
