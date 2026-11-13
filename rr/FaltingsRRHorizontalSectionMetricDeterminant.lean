import FaltingsRRHorizontalSectionComplexDeterminant
import FaltingsRRHorizontalFrameDeterminant
import FaltingsRRActualRestrictionDegree

/-! SOURCE ONLY / UNCOMPILED. The determinant of the actual canonical
section on the SAME numerator/unit point frames. The point multiplier is
computed from the actual ambient section, not assumed as a norm equality. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Faltings.Calculus
open scoped Classical BigOperators TensorProduct
local macro "sectionMetricLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionMetricDeg%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "sectionMetricGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p q : (sectionMetricLines% actualRRPrime) C)
  (hp : (C.f p.1).asIdeal = ⊥) (hpq : p ≠ q) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "E" => (sectionMetricLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "One" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Dq" => finitePrime ((sectionMetricLines% actualRRPrime) C) (InfinitePlace K) q
local notation "Nq" => (sectionMetricLines% actualRRDivisorSheaf) C hregular hdim Dq
local notation "hNq" => (sectionMetricLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim Dq
local notation "pU" => originalSupportedUnitDetData C E
local notation "pN" => originalSupportedCanonicalDetData C E Nq hNq
local instance : IsIntegral (E).D := (sectionMetricLines% actualRRPrimeClosure_isIntegral) C p
attribute [local instance] coordinateAlgebra
attribute [local instance] instFieldPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instFiniteDimensionalPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instIsSeparablePrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C E)
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

omit [NumberField K] in
private theorem actualRRSectionMetricRow_generic {L : Type} {a b l : ℕ} (f : L ≃ Fin l)
    (h1 : a = l) (h2 : b = l) (h3 : b = a) (i : Fin a) :
    ((finCongr h1).trans f.symm) i = ((finCongr h2).trans f.symm) ((finCongr h3).symm i) := by
  simp only [Equiv.trans_apply, finCongr_apply, finCongr_symm]
  congr 1

set_option maxHeartbeats 1000000 in
/-- The retained canonical section determinant and the actual pointwise
section norms give the SAME canonical frame norm product. Both arithmetic
frames and both complex frame determinants are retained. -/
theorem actualRRHorizontalPrimeSection_metric_determinant :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Fintype J := Fintype.ofFinite _
    ‖σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)‖ *
      actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected Dq 0 =
    actualRRRestrictionUnitFrameNorm C E σ *
      ∏ j : J, ‖actualRRHorizontalPrimeSectionMetricScalar C hregular hdim p q hp σ
        hSmooth P A hConnected j‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Fintype J := Fintype.ofFinite _
  let r := finCongr (actualRRHorizontalPrimeSectionRank C hregular hdim p q hp hpq)
  let eN := actualRRRestrictionCanonicalPointIndexEquiv C hregular hdim E σ
    hSmooth P A hConnected Dq
  let eU := actualRRRestrictionUnitPointIndexEquiv C E σ
  let bN := originalSupportedCanonicalPointBasis C E Nq hNq σ
  let bU := actualRRHorizontalPrimeSectionUnitBasis C hregular hdim p q hp hpq σ
  let bRows := (Pi.basisFun ℂ J).reindex eN.symm
  let e := actualRRHorizontalPrimeSectionComplexEquiv C hregular hdim p q hp hpq σ
  let EN := actualRRRestrictionFiniteMetricEvaluationEquiv C hregular hdim E σ
    hSmooth P A hConnected Dq
  let EU := actualRRRestrictionUnitMetricEvaluationEquiv C E σ
  let m : Fin (pN).rank → ℂ := fun i => actualRRHorizontalPrimeSectionMetricScalar
    C hregular hdim p q hp σ hSmooth P A hConnected (eN i)
  have hrow (i : Fin (pN).rank) : eN i = eU (r.symm i) :=
    actualRRSectionMetricRow_generic (Fintype.equivFin J) _ _ _ i
  have hEN : ∀ x j, EN x j =
      (sectionMetricGreen% ActualRRPointGreenDatum.coordinate)
        ((sectionMetricGreen% actualRRFiniteSheafListPointGreenDatum) C hregular hdim σ hSmooth P A
          hConnected Dq.1 Dq.1.support.toList (primeHorizontalOriginalPoint C E σ j))
        (actualRRRestrictionPointEvaluation C E σ Nq j x) /
      ((sectionMetricGreen% ActualRRPointGreenDatum.coefficient)
        ((sectionMetricGreen% actualRRFiniteSheafListPointGreenDatum) C hregular hdim σ hSmooth P A
          hConnected Dq.1 Dq.1.support.toList (primeHorizontalOriginalPoint C E σ j)) : ℂ) := by
    intro x j
    unfold EN actualRRRestrictionFiniteMetricEvaluationEquiv
    rw [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
      actualRRRestrictionPointEvaluationEquiv_apply, LinearEquiv.trans_apply,
      LinearEquiv.smulOfNeZero_apply, smul_eq_mul, div_eq_inv_mul]
    rfl
  have hEU : ∀ x j, EU x j =
      (sectionMetricGreen% ActualRRPointGreenDatum.coordinate)
        ((sectionMetricGreen% actualRRUnitPointGreenDatum) C σ (primeHorizontalOriginalPoint C E σ j))
        (actualRRRestrictionPointEvaluation C E σ One j x) := by
    intro x j
    unfold EU actualRRRestrictionUnitMetricEvaluationEquiv
    rw [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
      actualRRRestrictionPointEvaluationEquiv_apply]
    rfl
  have hbU : ∀ k, bU k = originalSupportedUnitPointBasis C E σ (r.symm k) := by
    intro k
    simp only [bU, actualRRHorizontalPrimeSectionUnitBasis, Basis.reindex_apply]
    rfl
  have hunit : LinearMap.toMatrix bU bRows EU.toLinearMap =
      Matrix.reindex r r (actualRRRestrictionUnitMetricMatrix C E σ) := by
    ext i k
    rw [LinearMap.toMatrix_apply, Basis.repr_reindex_apply,
      Pi.basisFun_repr, Equiv.symm_symm, LinearEquiv.coe_coe]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply,
      (sectionMetricDeg% actualRRRestrictionUnitMetricMatrix_apply), hEU, hbU]
    exact congrArg (fun j => (sectionMetricGreen% ActualRRPointGreenDatum.coordinate)
        ((sectionMetricGreen% actualRRUnitPointGreenDatum) C σ (primeHorizontalOriginalPoint C E σ j))
        (actualRRRestrictionPointEvaluation C E σ One j
          (originalSupportedUnitPointBasis C E σ (r.symm k)))) (hrow i)
  have hmatrix : LinearMap.toMatrix bU bRows (EN.toLinearMap.comp e.toLinearMap) =
      Matrix.diagonal m * LinearMap.toMatrix bU bRows EU.toLinearMap := by
    ext i k
    have hrep : ∀ x : J → ℂ, bRows.repr x i = x (eN i) := by
      intro x
      rw [Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm]
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_mul, LinearMap.toMatrix_apply, hrep, hrep,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
    rw [hEN, hEU, actualRRHorizontalPrimeSectionComplexEquiv_fibre]
    exact actualRRHorizontalPrimeSectionMetricScalar_apply C hregular hdim p q hp σ
        hSmooth P A hConnected (eN i)
        (actualRRRestrictionPointEvaluation C E σ One (eN i) (bU k))
  have h := actualRRFrameDeterminant_precompose bU bN bRows e EN.toLinearMap
  rw [hmatrix, actualRRFrameDeterminant_diagonal, hunit, Matrix.det_reindex_self] at h
  have hd : determinantScalar bU bN e =
      σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq) :=
    actualRRHorizontalPrimeSectionComplexEquiv_determinant C hregular hdim p q hp hpq σ
  rw [hd] at h
  have hprod : (∏ i : Fin (pN).rank, ‖m i‖) =
      ∏ j : J, ‖actualRRHorizontalPrimeSectionMetricScalar C hregular hdim p q hp σ
        hSmooth P A hConnected j‖ :=
    Equiv.prod_comp eN (fun j => ‖actualRRHorizontalPrimeSectionMetricScalar C hregular hdim p q hp σ
        hSmooth P A hConnected j‖)
  rw [hprod] at h
  have hN : actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected Dq 0 =
      ‖(LinearMap.toMatrix bN bRows EN.toLinearMap).det‖ := by
    rw [actualRRRestrictionCanonicalFrameNorm_eq_det C hregular hdim E σ hSmooth P A hConnected Dq]
    unfold actualRRRestrictionCanonicalMetricMatrix
    dsimp only
  rw [hN, actualRRRestrictionUnitFrameNorm_eq_det]
  exact h.symm.trans (mul_comm _ _)

/-- This scalar norm is exactly the existing constructed singleton fibre
norm, by the original weighted Hermitian-core formula. -/
theorem actualRRHorizontalPrimeSectionMetricScalar_norm
    (j : (letI : Algebra K ℂ := σ.toAlgebra; J)) :
    letI : Algebra K ℂ := σ.toAlgebra
    ‖actualRRHorizontalPrimeSectionMetricScalar C hregular hdim p q hp σ
      hSmooth P A hConnected j‖ =
    actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected
      Dq.1 Dq.1.support.toList (primeHorizontalOriginalPoint C E σ j)
      (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let x := primeHorizontalOriginalPoint C E σ j
  let d := (sectionMetricGreen% actualRRFiniteSheafListPointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected Dq.1 Dq.1.support.toList x
  let v := actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j
  have h := geometricFibreWeightedHermitianCore_norm (complexLine C σ Nq) x.val
    ((sectionMetricGreen% ActualRRPointGreenDatum.coordinate) d)
    ((sectionMetricGreen% ActualRRPointGreenDatum.coefficient) d)
    ((sectionMetricGreen% ActualRRPointGreenDatum.coefficient_pos) d) v
  change actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected
    Dq.1 Dq.1.support.toList x v =
      ‖(sectionMetricGreen% ActualRRPointGreenDatum.coordinate) d v‖ /
        (sectionMetricGreen% ActualRRPointGreenDatum.coefficient) d at h
  rw [h]
  change ‖(sectionMetricGreen% ActualRRPointGreenDatum.coordinate) d v /
      ((sectionMetricGreen% ActualRRPointGreenDatum.coefficient) d : ℂ)‖ =
    ‖(sectionMetricGreen% ActualRRPointGreenDatum.coordinate) d v‖ /
      (sectionMetricGreen% ActualRRPointGreenDatum.coefficient) d
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ((sectionMetricGreen% ActualRRPointGreenDatum.coefficient_pos) d)]

/-- Requested actual norm equation, now entirely on the already constructed
Green fibre norms and the retained canonical numerator/unit frames. -/
theorem actualRRHorizontalPrimeSection_metric_frame :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Fintype J := Fintype.ofFinite _
    ‖σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)‖ *
      actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected Dq 0 =
    actualRRRestrictionUnitFrameNorm C E σ *
      ∏ j : J, actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected
        Dq.1 Dq.1.support.toList (primeHorizontalOriginalPoint C E σ j)
        (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Fintype J := Fintype.ofFinite _
  have h := actualRRHorizontalPrimeSection_metric_determinant C hregular hdim p q hp hpq σ
    hSmooth P A hConnected
  simpa only [actualRRHorizontalPrimeSectionMetricScalar_norm] using h

end ArithCoh.Faltings.RiemannRochConstruction
