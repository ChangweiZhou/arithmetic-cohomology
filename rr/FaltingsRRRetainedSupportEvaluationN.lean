import FaltingsRRActualFullSupportFrameEvaluation
import FaltingsRRActualRestrictionDegree
import FaltingsRRActualSupportGramDeterminant
import FaltingsRRActualSupportFrameScalarApplication

/-! The ORIGINAL retained numerator quotient vector, with its canonical basis
scalar, evaluated in stored Green coordinates (numerator part of
`FaltingsRRActualRetainedSupportEvaluation`; the unit specialisation is not
needed on the short horizontal-insertion route). -/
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
    let L := fun p => actualRRWeightedPointCoordinate C σ p (c p) (w p)
    let cJ := fun j => c (primeHorizontalOriginalPoint C E σ j)
    let wJ := fun j => w (primeHorizontalOriginalPoint C E σ j)
    let hwJ := fun j => hw (primeHorizontalOriginalPoint C E σ j)
    ‖actualRREvaluatedSuffixForm C σ hSmooth (complexLine C σ N)
        (complexLine_locallyRankOne C σ N hN) L ss
      ((actualRRFullSupportQuotientExterior C E σ N hN).symm
        (topDetVector (originalSupportedRetainedPointBasis C E N hN σ)))‖ =
      ‖σ (originalSupportedBasisChangeScalar C E N hN)‖ *
        ‖(actualRRSupportFrameMetricMatrix C E σ N hN cJ wJ hwJ).det‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro L cJ wJ hwJ
  rw [originalSupportedRetainedPointVector_canonical, LinearEquiv.map_smul, LinearMap.map_smul,
    norm_smul]
  refine congrArg (‖σ (originalSupportedBasisChangeScalar C E N hN)‖ * ·) ?_
  have h := actualRRFullSupportFrameEvaluation C E σ hSmooth N hN
    (originalSupportedCanonicalPointBasis C E N hN σ)
    ((evalGram% actualRRSupportFrame_rank_card) C E σ N hN cJ wJ hwJ) L
  rw [h]
  refine congrArg (fun M : Matrix _ _ ℂ => ‖M.det‖) ?_
  ext i k
  simp only [actualRRSupportFrameMetricMatrix_apply, actualRRSupportFramePointIndex,
    Equiv.trans_apply, L, actualRRWeightedPointCoordinate, LinearMap.smul_apply,
    LinearEquiv.coe_coe, smul_eq_mul, div_eq_mul_inv, cJ, wJ, mul_comm]
end ArithCoh.Faltings.RiemannRochConstruction
