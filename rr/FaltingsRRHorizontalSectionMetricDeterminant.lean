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
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C E)
local instance : Fintype J := Fintype.ofFinite _
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The retained canonical section determinant and the actual pointwise
section norms give the SAME canonical frame norm product. Both arithmetic
frames and both complex frame determinants are retained. -/
theorem actualRRHorizontalPrimeSection_metric_determinant :
    ‖σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)‖ *
      actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected Dq 0 =
    actualRRRestrictionUnitFrameNorm C E σ *
      ∏ j : J, ‖actualRRHorizontalPrimeSectionMetricScalar C hregular hdim p q hp σ
        hSmooth P A hConnected j‖ := by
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
  have hrow (i : Fin (pN).rank) : eN i = eU (r.symm i) := by
    apply (Fintype.equivFin J).injective
    simp only [eN, eU, actualRRRestrictionCanonicalPointIndexEquiv,
      actualRRRestrictionUnitPointIndexEquiv, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    apply Fin.ext
    rfl
  have hunit : LinearMap.toMatrix bU bRows EU.toLinearMap =
      Matrix.reindex r r (actualRRRestrictionUnitMetricMatrix C E σ) := by
    ext i k
    simp only [bU, bRows, actualRRHorizontalPrimeSectionUnitBasis,
      LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Pi.basisFun_repr,
      Equiv.symm_symm, Basis.reindex_apply, Matrix.reindex_apply,
      actualRRRestrictionUnitMetricMatrix]
    rw [hrow]
    rfl
  have hmatrix : LinearMap.toMatrix bU bRows (EN.toLinearMap.comp e.toLinearMap) =
      Matrix.diagonal m * LinearMap.toMatrix bU bRows EU.toLinearMap := by
    ext i k
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_mul]
    simp only [bRows, Basis.repr_reindex_apply, Pi.basisFun_repr,
      Equiv.symm_symm, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.toMatrix_apply]
    change EN (e (bU k)) (eN i) = m i * EU (bU k) (eN i)
    simp only [EN, EU, actualRRRestrictionFiniteMetricEvaluationEquiv,
      actualRRRestrictionUnitMetricEvaluationEquiv, LinearEquiv.trans_apply,
      LinearEquiv.piCongrRight_apply, actualRRRestrictionPointEvaluationEquiv_apply,
      LinearEquiv.smulOfNeZero_apply, smul_eq_mul]
    rw [actualRRHorizontalPrimeSectionComplexEquiv_fibre]
    simpa only [m, div_eq_mul_inv, mul_comm] using
      actualRRHorizontalPrimeSectionMetricScalar_apply C hregular hdim p q hp σ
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
    Equiv.prod_comp eN _
  rw [hprod] at h
  rw [actualRRRestrictionCanonicalFrameNorm_eq_det,
    actualRRRestrictionUnitFrameNorm_eq_det]
  change ‖σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)‖ *
      ‖(LinearMap.toMatrix bN bRows EN.toLinearMap).det‖ = _
  simpa only [mul_comm] using h.symm


/-- This scalar norm is exactly the existing constructed singleton fibre
norm, by the original weighted Hermitian-core formula. -/
theorem actualRRHorizontalPrimeSectionMetricScalar_norm (j : J) :
    ‖actualRRHorizontalPrimeSectionMetricScalar C hregular hdim p q hp σ
      hSmooth P A hConnected j‖ =
    actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected
      Dq.1 Dq.1.support.toList (primeHorizontalOriginalPoint C E σ j)
      (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j) := by
  let x := primeHorizontalOriginalPoint C E σ j
  let d := (sectionMetricGreen% actualRRFiniteSheafListPointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected Dq.1 Dq.1.support.toList x
  let v := actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j
  have h := geometricFibreWeightedHermitianCore_norm (complexLine C σ Nq) x.val
    d.coordinate d.coefficient d.coefficient_pos v
  change actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected
    Dq.1 Dq.1.support.toList x v = ‖d.coordinate v‖ / d.coefficient at h
  rw [h]
  change ‖d.coordinate v / (d.coefficient : ℂ)‖ = ‖d.coordinate v‖ / d.coefficient
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos d.coefficient_pos]

/-- Requested actual norm equation, now entirely on the already constructed
Green fibre norms and the retained canonical numerator/unit frames. -/
theorem actualRRHorizontalPrimeSection_metric_frame :
    ‖σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)‖ *
      actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected Dq 0 =
    actualRRRestrictionUnitFrameNorm C E σ *
      ∏ j : J, actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected
        Dq.1 Dq.1.support.toList (primeHorizontalOriginalPoint C E σ j)
        (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j) := by
  have h := actualRRHorizontalPrimeSection_metric_determinant C hregular hdim p q hp hpq σ
    hSmooth P A hConnected
  simpa only [actualRRHorizontalPrimeSectionMetricScalar_norm] using h

end ArithCoh.Faltings.RiemannRochConstruction
