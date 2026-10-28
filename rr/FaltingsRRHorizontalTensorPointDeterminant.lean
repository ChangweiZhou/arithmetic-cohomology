import FaltingsRRHorizontalTensorComplexPoint
import FaltingsRRHorizontalTensorPointScalar

/-! SOURCE ONLY / UNCOMPILED. The two actual ideal-functional maps have the
same pointwise diagonal scalar. Their retained canonical frame determinants
therefore give the exact archimedean tensor defect, with the original unit
frame still present. No metric or determinant compatibility is an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Archimedean
open scoped Classical BigOperators TensorProduct
local macro "tensorPointTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "tensorPointDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X] (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
  (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local instance : Fintype J := Fintype.ofFinite _
local notation "q[" j "]" => primeHorizontalOriginalPoint C E σ j
local notation "LM" => sheafTensor L M
local notation "hLM" => sheafTensor_locallyRankOne L M hL hM
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Qσ[" N "]" => HR (baseHom (complexFibreMap C σ))
  (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0
variable
  (dL : ∀ q : ComplexRationalPoint C σ, (tensorPointDatum% ActualRRPointGreenDatum) C σ L q)
  (dM : ∀ q : ComplexRationalPoint C σ, (tensorPointDatum% ActualRRPointGreenDatum) C σ M q)
local notation "dLM" => fun q => (tensorPointDatum% actualRRTensorPointGreenDatum)
  C σ L M hL hM q (dL q) (dM q)
local notation "cL" => fun j => (tensorPointDatum% ActualRRPointGreenDatum.coordinate) (dL q[j])
local notation "cM" => fun j => (tensorPointDatum% ActualRRPointGreenDatum.coordinate) (dM q[j])
local notation "cLM" => fun j => (tensorPointDatum% ActualRRPointGreenDatum.coordinate) (dLM q[j])
local notation "wL" => fun j => (tensorPointDatum% ActualRRPointGreenDatum.coefficient) (dL q[j])
local notation "wM" => fun j => (tensorPointDatum% ActualRRPointGreenDatum.coefficient) (dM q[j])
local notation "wLM" => fun j => (tensorPointDatum% ActualRRPointGreenDatum.coefficient) (dLM q[j])
local notation "hwL" => fun j => (tensorPointDatum% ActualRRPointGreenDatum.coefficient_pos) (dL q[j])
local notation "hwM" => fun j => (tensorPointDatum% ActualRRPointGreenDatum.coefficient_pos) (dM q[j])
local notation "hwLM" => fun j => (tensorPointDatum% ActualRRPointGreenDatum.coefficient_pos) (dLM q[j])
local notation "vL" => actualRRSupportWeightedEvaluation C E σ L cL wL hwL
local notation "vM" => actualRRSupportWeightedEvaluation C E σ M cM wM hwM
local notation "vLM" => actualRRSupportWeightedEvaluation C E σ LM cLM wLM hwLM
local notation "vU" => actualRRRestrictionUnitMetricEvaluationEquiv C E σ
local notation "m[" j "]" => actualRRNormTensorPointScalar C E σ L M hL hM j (cM j) * (wM j : ℂ)
local notation "bL" => originalSupportedCanonicalPointBasis C E L hL σ
local notation "bM" => originalSupportedCanonicalPointBasis C E M hM σ
local notation "bLM" => originalSupportedCanonicalPointBasis C E LM hLM σ
local notation "bU" => originalSupportedUnitPointBasis C E σ


/-- Generic form: point-frame determinant scalar identity, with the source
basis reindexed along `r` and the row frames compared through `hidx`. -/
private theorem actualRRPointFrameDeterminant_reindex_scalar
    {V W ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [Fintype ι] [DecidableEq ι] {k n : ℕ}
    (bV : Basis (Fin k) ℂ V) (bW : Basis (Fin n) ℂ W) (r : Fin k ≃ Fin n)
    (idxV : Fin k ≃ ι) (idxW : Fin n ≃ ι) (hidx : ∀ i, idxV (r.symm i) = idxW i)
    (e : V ≃ₗ[ℂ] W) (lV : V →ₗ[ℂ] (ι → ℂ)) (lW : W →ₗ[ℂ] (ι → ℂ))
    (s : ι → ℂ) (h : ∀ x i, lW (e x) i = s i * lV x i) :
    ‖determinantScalar (bV.reindex r) bW e‖ *
      ‖(LinearMap.toMatrix bW ((Pi.basisFun ℂ ι).reindex idxW.symm) lW).det‖ =
    (∏ i : ι, ‖s i‖) *
      ‖(LinearMap.toMatrix bV ((Pi.basisFun ℂ ι).reindex idxV.symm) lV).det‖ := by
  have hd := actualRRPointFrameDeterminant_scalar (bV.reindex r) bW idxW e lV lW s h
  have hr : ((Pi.basisFun ℂ ι).reindex idxV.symm).reindex r =
      (Pi.basisFun ℂ ι).reindex idxW.symm := by
    apply Basis.eq_of_apply_eq
    intro i
    simp only [Basis.reindex_apply, Equiv.symm_symm, hidx]
  have hre := actualRRFrameDeterminant_reindex bV ((Pi.basisFun ℂ ι).reindex idxV.symm) r lV
  rw [hr] at hre
  rw [hre] at hd
  exact hd

omit [IsIntegral C.X] in
private theorem actualRRNormTensorRight_weighted (x : Qσ[M]) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    vU (actualRRNormTensorRightComplexEquiv C E L M hL hM σ x) j = m[j] * vM x j := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hU : ∀ y, vU y j = actualRRDoublePullbackUnitCoordinate (complexFibreι C σ) q[j].val
      (actualRRRestrictionPointEvaluation C E σ O j y) := by
    intro y
    unfold actualRRRestrictionUnitMetricEvaluationEquiv
    rw [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
      actualRRRestrictionPointEvaluationEquiv_apply]
    rfl
  rw [hU, actualRRNormTensorRightComplex_point C E L M hL hM σ j x,
    actualRRNormTensorRightPoint_scalar C E σ L M hL hM j (cM j)]
  rw [actualRRSupportWeightedEvaluation_apply]
  have hm : (wM j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hwM j))
  field_simp

omit [IsIntegral C.X] in
private theorem actualRRNormTensorProduct_weighted (x : Qσ[LM]) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    vL (actualRRNormTensorProductComplexEquiv C E L M hL hM σ x) j = m[j] * vLM x j := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : (tensorPointDatum% ActualRRPointGreenDatum.coordinate) (dLM q[j]) =
      (tensorPointTensor% actualRRArithmeticTensorPointCoordinates) C σ q[j] L M hL hM
        (cL j) (cM j) := rfl
  have hw : (tensorPointDatum% ActualRRPointGreenDatum.coefficient) (dLM q[j]) =
      wL j * wM j := rfl
  rw [actualRRSupportWeightedEvaluation_apply,
    actualRRNormTensorProductComplex_point C E L M hL hM σ j x,
    actualRRNormTensorProductPoint_scalar C E σ L M hL hM j (cL j) (cM j),
    actualRRSupportWeightedEvaluation_apply]
  simp only [hc, hw]
  have hl : (wL j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hwL j))
  have hm : (wM j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hwM j))
  rw [Complex.ofReal_mul]
  field_simp
  rfl

/-- Actual right-map determinant in the retained numerator/unit frames. -/
theorem actualRRNormTensorRight_frameNorm :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ‖σ (actualRRNormTensorRightDeterminant C E L M hL hM)‖ *
      actualRRRestrictionUnitFrameNorm C E σ =
    (∏ j : J, ‖m[j]‖) * actualRRDatumRestrictionFrameNorm C E M hM σ dM := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r := finCongr (actualRRNormTensorRightRank C E L M hL hM)
  let idxM := actualRRSupportFramePointIndex C E σ M hM cM wM hwM
  let idxU := actualRRRestrictionUnitPointIndexEquiv C E σ
  have hidx : ∀ i, idxM (r.symm i) = idxU i := by
    intro i
    simp only [idxM, idxU, actualRRSupportFramePointIndex,
      actualRRRestrictionUnitPointIndexEquiv, Equiv.trans_apply]
    congr 1
  rw [← actualRRNormTensorRightComplex_determinant C E L M hL hM σ,
    actualRRRestrictionUnitFrameNorm_eq_det C E σ]
  unfold actualRRDatumRestrictionFrameNorm actualRRSupportFrameMetricMatrix
    actualRRRestrictionUnitMetricMatrix
  have key := actualRRPointFrameDeterminant_reindex_scalar bM bU r idxM idxU hidx
    (actualRRNormTensorRightComplexEquiv C E L M hL hM σ)
    (vM).toLinearMap (vU).toLinearMap (fun j => m[j])
    (actualRRNormTensorRight_weighted C E L M hL hM σ dM)
  convert key using 3

omit [IsIntegral C.X] in
/-- Actual product-map determinant with the SAME diagonal scalar product. -/
theorem actualRRNormTensorProduct_frameNorm :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ‖σ (actualRRNormTensorProductDeterminant C E L M hL hM)‖ *
      actualRRDatumRestrictionFrameNorm C E L hL σ dL =
    (∏ j : J, ‖m[j]‖) * actualRRDatumRestrictionFrameNorm C E LM hLM σ dLM := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r := finCongr (actualRRNormTensorProductRank C E L M hL hM)
  let idxLM := actualRRSupportFramePointIndex C E σ LM hLM cLM wLM hwLM
  let idxL := actualRRSupportFramePointIndex C E σ L hL cL wL hwL
  have hidx : ∀ i, idxLM (r.symm i) = idxL i := by
    intro i
    simp only [idxLM, idxL, actualRRSupportFramePointIndex, Equiv.trans_apply]
    congr 1
  rw [← actualRRNormTensorProductComplex_determinant C E L M hL hM σ]
  unfold actualRRDatumRestrictionFrameNorm actualRRSupportFrameMetricMatrix
  have key := actualRRPointFrameDeterminant_reindex_scalar bLM bL r idxLM idxL hidx
    (actualRRNormTensorProductComplexEquiv C E L M hL hM σ)
    (vLM).toLinearMap (vL).toLinearMap (fun j => m[j])
    (actualRRNormTensorProduct_weighted C E L M hL hM σ dL dM)
  convert key using 3

/-- Exact point-frame tensor equation on the SAME retained arithmetic bases.
This closes the complex side of the two equal-cokernel index formulas. -/
theorem actualRRNormTensor_frameNorm_cross_mul :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRDatumRestrictionFrameNorm C E LM hLM σ dLM *
      actualRRRestrictionUnitFrameNorm C E σ *
      ‖σ (actualRRNormTensorRightDeterminant C E L M hL hM)‖ =
    actualRRDatumRestrictionFrameNorm C E L hL σ dL *
      actualRRDatumRestrictionFrameNorm C E M hM σ dM *
      ‖σ (actualRRNormTensorProductDeterminant C E L M hL hM)‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hR := actualRRNormTensorRight_frameNorm C E L M hL hM σ dM
  have hP := actualRRNormTensorProduct_frameNorm C E L M hL hM σ dL dM
  calc
    _ = actualRRDatumRestrictionFrameNorm C E LM hLM σ dLM *
        (‖σ (actualRRNormTensorRightDeterminant C E L M hL hM)‖ *
          actualRRRestrictionUnitFrameNorm C E σ) := by ring
    _ = actualRRDatumRestrictionFrameNorm C E LM hLM σ dLM *
        ((∏ j : J, ‖m[j]‖) * actualRRDatumRestrictionFrameNorm C E M hM σ dM) := by rw [hR]
    _ = actualRRDatumRestrictionFrameNorm C E M hM σ dM *
        ((∏ j : J, ‖m[j]‖) * actualRRDatumRestrictionFrameNorm C E LM hLM σ dLM) := by ring
    _ = actualRRDatumRestrictionFrameNorm C E M hM σ dM *
        (‖σ (actualRRNormTensorProductDeterminant C E L M hL hM)‖ *
          actualRRDatumRestrictionFrameNorm C E L hL σ dL) := by rw [← hP]
    _ = _ := by ring
end ArithCoh.Faltings.RiemannRochConstruction
