import FaltingsRRActualFullSupportFrameEvaluation
import FaltingsRRActualRestrictionDegree
import FaltingsRRActualSupportGramDeterminant
import FaltingsRRActualSupportFrameScalarApplication

/-! SOURCE ONLY / UNCOMPILED. The two ORIGINAL retained quotient vectors,
with their own canonical basis scalars, evaluated in the same stored Green
coordinates. Neither scalar nor the unit determinant is discarded. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local instance : Fintype J := Fintype.ofFinite _
local notation "f" => complexFibreMap C σ
local notation "φ" => baseHom f
local notation "ss" => primeHorizontalOrderedPoints C E σ
local notation "Pt" => ComplexRationalPoint C σ


local macro "evalGram%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSupportGramDeterminant
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "evalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "evalGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "evalUnitRank%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-- Actual numerator canonical matrix, followed by its retained scalar. -/
theorem actualRRRetainedSupportEvaluation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (c : ∀ p : Pt, GeometricComplexPointFibre (complexLine C σ N) p.val ≃ₗ[ℂ] ℂ)
    (w : Pt → ℝ) (hw : ∀ p, 0 < w p) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let L :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  fun p => actualRRWeightedPointCoordinate C σ p (c p) (w p)
    let cJ := fun j => c (primeHorizontalOriginalPoint C E σ j)
    let wJ := fun j => w (primeHorizontalOriginalPoint C E σ j)
    let hwJ := fun j => hw (primeHorizontalOriginalPoint C E σ j)
    ‖actualRREvaluatedSuffixForm C σ hSmooth (complexLine C σ N)
        (complexLine_locallyRankOne C σ N hN) L ss
      ((actualRRFullSupportQuotientExterior C E σ N hN).symm
        (topDetVector (originalSupportedRetainedPointBasis C E N hN σ)))‖ =
      ‖σ (originalSupportedBasisChangeScalar C E N hN)‖ *
        ‖(actualRRSupportFrameMetricMatrix C E σ N hN cJ wJ hwJ).det‖ := by
  let cJ := fun j => c (primeHorizontalOriginalPoint C E σ j)
  let wJ := fun j => w (primeHorizontalOriginalPoint C E σ j)
  let hwJ := fun j => hw (primeHorizontalOriginalPoint C E σ j)
  rw [originalSupportedRetainedPointVector_canonical, map_smul, map_smul, norm_smul]
  congr 1
  have h := actualRRFullSupportFrameEvaluation C E σ hSmooth N hN
    (originalSupportedCanonicalPointBasis C E N hN σ)
    ((evalGram% actualRRSupportFrame_rank_card) C E σ N hN cJ wJ hwJ)
    (fun p => actualRRWeightedPointCoordinate C σ p (c p) (w p))
  rw [h]
  congr 2
  ext i k
  simp only [actualRRSupportFrameMetricMatrix_apply, actualRRSupportFramePointIndex,
    Equiv.trans_apply, actualRRWeightedPointCoordinate, LinearMap.smul_apply,
    LinearEquiv.coe_coe, smul_eq_mul, div_eq_mul_inv, cJ, wJ, mul_comm]

/-- Actual unit canonical matrix, with its OWN retained scalar and frame. -/
theorem actualRRRetainedUnitSupportEvaluation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let U :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  SheafOfModules.unit C.X.ringCatSheaf
    let hU := (evalUnitRank% originalSupportedUnitLine) C
    let a := (evalGreen% actualRRUnitPointGreenDatum) C σ
    let L := fun p => actualRRWeightedPointCoordinate C σ p (a p).coordinate (a p).coefficient
    ‖actualRREvaluatedSuffixForm C σ hSmooth (complexLine C σ U)
        (complexLine_locallyRankOne C σ U hU) L ss
      ((actualRRFullSupportQuotientExterior C E σ U hU).symm
        (topDetVector (originalSupportedRetainedPointBasis C E U hU σ)))‖ =
      ‖σ (originalSupportedUnitBasisChangeScalar C E)‖ * actualRRRestrictionUnitFrameNorm C E σ := by
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := (evalUnitRank% originalSupportedUnitLine) C
  let a := (evalGreen% actualRRUnitPointGreenDatum) C σ
  rw [originalSupportedRetainedUnitPointVector_canonical, map_smul, map_smul, norm_smul]
  congr 1
  have h := actualRRFullSupportFrameEvaluation C E σ hSmooth U hU
    (originalSupportedUnitPointBasis C E σ)
    ((evalUnit% actualRRRestrictionUnit_rank_card) C E σ)
    (fun p => actualRRWeightedPointCoordinate C σ p (a p).coordinate (a p).coefficient)
  rw [h, actualRRRestrictionUnitFrameNorm_eq_det]
  congr 2
  ext i k
  simp only [actualRRRestrictionUnitMetricMatrix, LinearMap.toMatrix_apply,
    Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm,
    actualRRRestrictionUnitPointIndexEquiv, actualRRRestrictionUnitMetricEvaluationEquiv,
    LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    actualRRRestrictionPointEvaluationEquiv_apply, Equiv.trans_apply,
    actualRRWeightedPointCoordinate, LinearMap.smul_apply, LinearEquiv.coe_coe,
    a, evalGreen% actualRRUnitPointGreenDatum, Complex.ofReal_one, inv_one, one_smul]
end ArithCoh.Faltings.RiemannRochConstruction
