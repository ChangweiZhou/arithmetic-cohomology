import FaltingsRRHorizontalRestrictionIsoDegree
import FaltingsRRActualRestrictionDegree

/-! SOURCE ONLY / UNCOMPILED. The ambient arithmetic unit has restriction
degree zero, after retaining and comparing its canonical numerator with the
actual H0(E,O_E) denominator. Neither determinant lattice is set to one. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Archimedean
open scoped Classical BigOperators TensorProduct
local macro "unitDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "φ" => baseHom (E.ι ≫ C.f)
local notation "HO" => HR φ ((Scheme.Modules.pullback E.ι).obj O) 0
local notation "HU" => HR φ (SheafOfModules.unit E.D.ringCatSheaf) 0
local notation "pO" => originalSupportedCanonicalDetData C E O hO
local notation "pU" => originalSupportedUnitDetData C E
local notation "eU" => originalSupportedPullbackUnitH0Equiv C E
local notation "gU" => baseChangeEquiv (K := K) eU
local instance : Module.Finite (𝓞 K) HO := curve_restrict_H0_finite C E O hO
local instance : Module.Finite (𝓞 K) HU := originalSupportedUnitH0_finite C E
local instance : Module.Projective (𝓞 K) HO := H0_projective E _ (pullback_locallyRankOne E.ι O hO)
local instance : Module.Projective (𝓞 K) HU := H0_projective E _ (locallyRankOne_unit E.D)
local instance : Subsingleton (HU ⧸ LinearMap.range (eU).toLinearMap) :=
  Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (eU).surjective)

private theorem actualRRUnitRestriction_rank :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (pO).rank = (pU).rank := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := Fintype.card_congr (((pO).basis.map gU).indexEquiv (pU).basis)
  simpa only [Fintype.card_fin] using h
private def actualRRUnitRestrictionDeterminant :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    K :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  determinantScalar ((pO).basis.reindex (finCongr (actualRRUnitRestriction_rank C E))) (pU).basis gU
private theorem actualRRUnitRestrictionDeterminant_ne_zero :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRUnitRestrictionDeterminant C E ≠ 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  determinantScalar_ne_zero _ _ _

private theorem actualRRUnitRestriction_finite :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    -Real.log (ActualBoundaryFlag.latticeNorm (originalSupportedNormLineCanonicalLattice C E O hO)) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (actualRRUnitRestrictionDeterminant C E)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b := (pO).basis.reindex (finCongr (actualRRUnitRestriction_rank C E))
  have hb : (IntegralDeterminantData.ofBasis (𝓞 K) K HO b).lattice = (pO).lattice := by
    apply Units.ext
    rw [(IntegralDeterminantData.ofBasis (𝓞 K) K HO b).lattice_eq, detIdeal_reindex, ← (pO).lattice_eq]
  have h := originalActualMap_card_times_norm b (pU).basis (eU).toLinearMap (eU).injective
  have hg : originalFiniteCokernelGenericEquiv (eU).toLinearMap (eU).injective = gU := by
    ext x
    rfl
  have hc : Nat.card (HU ⧸ LinearMap.range (eU).toLinearMap) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [hg, hb, ActualBoundaryFlag.ofBasis_lattice_eq HU pU, hc, Nat.cast_one, one_mul] at h
  have hd (w : InfinitePlace K) : w (actualRRUnitRestrictionDeterminant C E) ≠ 0 :=
    map_ne_zero (actualRRUnitRestrictionDeterminant_ne_zero C E)
  have hl := congrArg Real.log h
  rw [Real.log_prod (fun w _ => pow_ne_zero _ (hd w))] at hl
  simp only [ActualBoundaryFlag.latticeNorm_mul, ActualBoundaryFlag.latticeNorm_inv,
    Real.log_mul (ActualBoundaryFlag.latticeNorm_ne_zero _) (inv_ne_zero (ActualBoundaryFlag.latticeNorm_ne_zero _)),
    Real.log_inv, Real.log_pow] at hl
  simp only [originalSupportedNormLineCanonicalLattice,
    ActualBoundaryFlag.latticeNorm_mul, ActualBoundaryFlag.latticeNorm_inv,
    Real.log_mul (ActualBoundaryFlag.latticeNorm_ne_zero _) (inv_ne_zero (ActualBoundaryFlag.latticeNorm_ne_zero _)),
    Real.log_inv]
  linarith

section Point
variable (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local instance : Fintype J := Fintype.ofFinite _
local notation "dO" => (unitDatum% actualRRUnitPointGreenDatum) C σ
local notation "bO" => originalSupportedCanonicalPointBasis C E O hO σ
local notation "bU" => originalSupportedUnitPointBasis C E σ

/-- The unit scalar extension already includes the inverse pullback-unit map.
Composing the SAME pullback-unit map therefore recovers the original numerator. -/
theorem actualRRUnitRestriction_scalarExtension (x : ℂ ⊗[K] (K ⊗[𝓞 K] HO)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalSupportedUnitPointScalarExtension C E σ
      (LinearEquiv.baseChange K ℂ _ _ gU x) =
    originalSupportedCanonicalPointScalarExtension C E O hO σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul z x =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add x y hx hy => simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy
      | tmul a x =>
          simp only [originalSupportedUnitPointScalarExtension, originalSupportedCanonicalPointScalarExtension,
            originalSupportedUnitQuotientEquiv, originalSupportedQuotientEquiv,
            LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, baseChangeEquiv,
            LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            LinearEquiv.symm_apply_apply]

private theorem actualRRUnitRestriction_pointDeterminant :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    determinantScalar ((bO).reindex (finCongr (actualRRUnitRestriction_rank C E))) bU
      (LinearEquiv.refl ℂ _) = σ (actualRRUnitRestrictionDeterminant C E) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b := (pO).basis.reindex (finCongr (actualRRUnitRestriction_rank C E))
  have h := imageDensity_det_baseChange_map (pU).basis
    (originalSupportedUnitPointScalarExtension C E σ) (fun i => gU (b i))
  have hv (i : Fin (pU).rank) :
      ((bO).reindex (finCongr (actualRRUnitRestriction_rank C E))) i =
      originalSupportedUnitPointScalarExtension C E σ ((1 : ℂ) ⊗ₜ[K] gU (b i)) := by
    rw [← LinearEquiv.baseChange_tmul, actualRRUnitRestriction_scalarExtension]
    rfl
  change (bU).det (fun i => ((bO).reindex (finCongr (actualRRUnitRestriction_rank C E))) i) = _
  simp_rw [hv]
  rw [h]
  rfl

/-- Both actual unit frames, including the original denominator, are compared
by the same scalar. The unit frame determinant is not asserted to be one. -/
theorem actualRRDatumRestrictionFrameNorm_unit :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRDatumRestrictionFrameNorm C E O hO σ dO =
      ‖σ (actualRRUnitRestrictionDeterminant C E)‖ * actualRRRestrictionUnitFrameNorm C E σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r := finCongr (actualRRUnitRestriction_rank C E)
  let c := fun j => (dO (primeHorizontalOriginalPoint C E σ j)).coordinate
  let w := fun j => (dO (primeHorizontalOriginalPoint C E σ j)).coefficient
  let hw := fun j => (dO (primeHorizontalOriginalPoint C E σ j)).coefficient_pos
  let rowsO := (Pi.basisFun ℂ J).reindex (actualRRSupportFramePointIndex C E σ O hO c w hw).symm
  let rowsU := (Pi.basisFun ℂ J).reindex (actualRRRestrictionUnitPointIndexEquiv C E σ).symm
  have hr : rowsO.reindex r = rowsU := by
    ext i j
    change (Pi.basisFun ℂ J) (actualRRSupportFramePointIndex C E σ O hO c w hw (r.symm i)) j =
      (Pi.basisFun ℂ J) (actualRRRestrictionUnitPointIndexEquiv C E σ i) j
    congr 2
    apply (Fintype.equivFin J).injective
    apply Fin.ext
    rfl
  have he : (actualRRSupportWeightedEvaluation C E σ O c w hw).toLinearMap =
      (actualRRRestrictionUnitMetricEvaluationEquiv C E σ).toLinearMap := by
    ext x j
    simp only [actualRRSupportWeightedEvaluation_apply, actualRRRestrictionUnitMetricEvaluationEquiv,
      LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, actualRRRestrictionPointEvaluationEquiv_apply,
      c, w, unitDatum% actualRRUnitPointGreenDatum, Complex.ofReal_one, div_one]
  have h := actualRRFrameDeterminant_reindex bO rowsO r
    (actualRRSupportWeightedEvaluation C E σ O c w hw).toLinearMap
  rw [hr, he] at h
  have hp := actualRRFrameDeterminant_precompose ((bO).reindex r) bU rowsU
    (LinearEquiv.refl ℂ _) (actualRRRestrictionUnitMetricEvaluationEquiv C E σ).toLinearMap
  simp only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id] at hp
  rw [actualRRUnitRestriction_pointDeterminant C E σ] at hp
  rw [← actualRRRestrictionUnitFrameNorm_eq_det C E σ] at hp
  exact h.symm.trans hp
end Point

/-- Unit degree zero is proved in the ORIGINAL canonical numerator and unit
frames; no unit-lattice trivialization or normalization premise is used. -/
theorem actualRRDatumRestrictionDegree_unit :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRDatumRestrictionDegree C E O hO
      (fun w => (unitDatum% actualRRUnitPointGreenDatum) C w.embedding) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hf := actualRRUnitRestriction_finite C E
  have hp (w : InfinitePlace K) := actualRRDatumRestrictionFrameNorm_unit C E w.embedding
  have hd (w : InfinitePlace K) : ‖w.embedding (actualRRUnitRestrictionDeterminant C E)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (map_ne_zero (actualRRUnitRestrictionDeterminant_ne_zero C E))
  simp only [actualRRDatumRestrictionDegree]
  simp_rw [hp, Real.log_mul (hd _) (ne_of_gt (actualRRRestrictionUnitFrameNorm_pos C E _)),
    add_sub_cancel_right, InfinitePlace.norm_embedding_eq]
  exact sub_eq_zero.mpr hf
end ArithCoh.Faltings.RiemannRochConstruction
