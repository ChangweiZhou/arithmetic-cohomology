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
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local instance : Fintype J := Fintype.ofFinite _
local notation "H" => HR (baseHom (complexFibreMap C σ))
  (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0
local notation "n" => (originalSupportedCanonicalDetData C E N hN).rank
local notation "b" => originalSupportedCanonicalPointBasis C E N hN σ
variable
  (c : ∀ j : ((letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField C E))), GeometricComplexPointFibre (complexLine C σ N)
    (primeHorizontalOriginalPoint C E σ j).val ≃ₗ[ℂ] ℂ)
  (w : ((letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField C E))) → ℝ) (hw : ∀ j, 0 < w j)

/-- These are the actual original evaluations followed by the caller's stored
coordinate/scaling datum; no new evaluation is introduced. -/
def actualRRSupportWeightedEvaluation :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    H ≃ₗ[ℂ] (J → ℂ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (actualRRRestrictionPointEvaluationEquiv C E σ N).trans
    (LinearEquiv.piCongrRight fun j => (c j).trans
      (LinearEquiv.smulOfNeZero ℂ ℂ (w j : ℂ)⁻¹
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hw j))))))

@[simp] theorem actualRRSupportWeightedEvaluation_apply (x : H) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRSupportWeightedEvaluation C E σ N c w hw x j =
      c j (actualRRRestrictionPointEvaluation C E σ N j x) / (w j : ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold actualRRSupportWeightedEvaluation
  rw [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, LinearEquiv.trans_apply,
    LinearEquiv.smulOfNeZero_apply, actualRRRestrictionPointEvaluationEquiv_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

include c w hw in
private theorem actualRRSupportFrame_rank_card :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    n = Fintype.card J := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 := Module.finrank_eq_card_basis
    ((b).map (actualRRSupportWeightedEvaluation C E σ N c w hw))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  exact h1.symm

/-- The original support order, not a choice of a new arithmetic basis. -/
def actualRRSupportFramePointIndex :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Fin n ≃ J :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (finCongr (actualRRSupportFrame_rank_card C E σ N hN c w hw)).trans
    (Fintype.equivFin J).symm

def actualRRSupportFrameMetricMatrix :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Matrix (Fin n) (Fin n) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  LinearMap.toMatrix b
    ((Pi.basisFun ℂ J).reindex (actualRRSupportFramePointIndex C E σ N hN c w hw).symm)
    (actualRRSupportWeightedEvaluation C E σ N c w hw).toLinearMap

@[simp] theorem actualRRSupportFrameMetricMatrix_apply (i k : Fin n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRSupportFrameMetricMatrix C E σ N hN c w hw i k =
      c (actualRRSupportFramePointIndex C E σ N hN c w hw i)
        (actualRRRestrictionPointEvaluation C E σ N
          (actualRRSupportFramePointIndex C E σ N hN c w hw i) (b k)) /
        (w (actualRRSupportFramePointIndex C E σ N hN c w hw i) : ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [actualRRSupportFrameMetricMatrix, LinearMap.toMatrix_apply,
    Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm, LinearEquiv.coe_coe]
  exact actualRRSupportWeightedEvaluation_apply C E σ N c w hw (b k) _

/-- Literal Gram matrix on the retained original numerator basis. -/
def actualRRSupportFrameCoordinateGram :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Matrix (Fin n) (Fin n) ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  fun k l =>
  ∑ j, star (c j (actualRRRestrictionPointEvaluation C E σ N j (b k)) / (w j : ℂ)) *
    (c j (actualRRRestrictionPointEvaluation C E σ N j (b l)) / (w j : ℂ))

theorem actualRRSupportFrameCoordinateGram_eq :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRSupportFrameCoordinateGram C E σ N hN c w =
      (actualRRSupportFrameMetricMatrix C E σ N hN c w hw).conjTranspose *
        actualRRSupportFrameMetricMatrix C E σ N hN c w hw := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext k l
  rw [Matrix.mul_apply]
  unfold actualRRSupportFrameCoordinateGram
  rw [← Equiv.sum_comp (actualRRSupportFramePointIndex C E σ N hN c w hw)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.conjTranspose_apply, actualRRSupportFrameMetricMatrix_apply,
    actualRRSupportFrameMetricMatrix_apply]

/-- Determinant metric readback; this is the same tiny proof for numerator and
unit and does not assume a global norm equation. -/
theorem actualRRSupportFrameCoordinateNorm_eq_det :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Real.sqrt (actualRRSupportFrameCoordinateGram C E σ N hN c w).det.re =
      ‖(actualRRSupportFrameMetricMatrix C E σ N hN c w hw).det‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [actualRRSupportFrameCoordinateGram_eq C E σ N hN c w hw,
    Matrix.det_mul, Matrix.det_conjTranspose]
  have h (d : ℂ) : (star d * d).re = ‖d‖ ^ 2 := by
    rw [show star d = (starRingEnd ℂ) d from rfl, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [h, Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 2000000 in
theorem actualRRSupportFrameMetricMatrix_det_ne_zero :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (actualRRSupportFrameMetricMatrix C E σ N hN c w hw).det ≠ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold actualRRSupportFrameMetricMatrix
  exact (LinearEquiv.isUnit_det (actualRRSupportWeightedEvaluation C E σ N c w hw) b
    ((Pi.basisFun ℂ J).reindex (actualRRSupportFramePointIndex C E σ N hN c w hw).symm)).ne_zero

include hw in
theorem actualRRSupportFrameCoordinateNorm_pos :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    0 < Real.sqrt (actualRRSupportFrameCoordinateGram C E σ N hN c w).det.re := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [actualRRSupportFrameCoordinateNorm_eq_det C E σ N hN c w hw]
  exact norm_pos_iff.mpr (actualRRSupportFrameMetricMatrix_det_ne_zero C E σ N hN c w hw)
end ArithCoh.Faltings.RiemannRochConstruction
