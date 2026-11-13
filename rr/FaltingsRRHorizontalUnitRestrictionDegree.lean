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
    (pO).rank = (pU).rank := by
  have h := Fintype.card_congr (((pO).basis.map gU).indexEquiv (pU).basis)
  simpa only [Fintype.card_fin] using h
private def actualRRUnitRestrictionDeterminant :
    K :=
  determinantScalar ((pO).basis.reindex (finCongr (actualRRUnitRestriction_rank C E))) (pU).basis gU
private theorem actualRRUnitRestrictionDeterminant_ne_zero :
    actualRRUnitRestrictionDeterminant C E ≠ 0 :=
  determinantScalar_ne_zero _ _ _

private theorem actualRRUnitRestriction_finite :
    -Real.log (ActualBoundaryFlag.latticeNorm (originalSupportedNormLineCanonicalLattice C E O hO)) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (actualRRUnitRestrictionDeterminant C E)) := by
  let b := (pO).basis.reindex (finCongr (actualRRUnitRestriction_rank C E))
  have hb : (IntegralDeterminantData.ofBasis (𝓞 K) K HO b).lattice = (pO).lattice := by
    apply Units.ext
    rw [(IntegralDeterminantData.ofBasis (𝓞 K) K HO b).lattice_eq]
    exact (detIdeal_reindex (pO).basis _ _).trans (pO).lattice_eq.symm
  have h := originalActualMap_card_times_norm b (pU).basis (eU).toLinearMap (eU).injective
  have hc : Nat.card (HU ⧸ LinearMap.range (eU).toLinearMap) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [hb, ActualBoundaryFlag.ofBasis_lattice_eq HU pU, hc, Nat.cast_one, one_mul] at h
  have hd (w : InfinitePlace K) : w (actualRRUnitRestrictionDeterminant C E) ≠ 0 :=
    (w.pos_iff.mpr (actualRRUnitRestrictionDeterminant_ne_zero C E)).ne'
  have hdet : determinantScalar b (pU).basis
      (originalFiniteCokernelGenericEquiv (eU).toLinearMap (eU).injective) =
      actualRRUnitRestrictionDeterminant C E := rfl
  dsimp only at h
  rw [hdet] at h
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
attribute [local instance] instFieldPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instFiniteDimensionalPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instIsSeparablePrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local instance : Fintype J := Fintype.ofFinite _
local notation "dO" => (unitDatum% actualRRUnitPointGreenDatum) C σ
local notation "bO" => originalSupportedCanonicalPointBasis C E O hO σ
local notation "bU" => originalSupportedUnitPointBasis C E σ
local notation "dCoord" => (unitDatum% ActualRRPointGreenDatum.coordinate)
local notation "dCoeff" => (unitDatum% ActualRRPointGreenDatum.coefficient)
local notation "dCoeffPos" => (unitDatum% ActualRRPointGreenDatum.coefficient_pos)

set_option maxHeartbeats 2000000 in
/-- The unit scalar extension already includes the inverse pullback-unit map.
Composing the SAME pullback-unit map therefore recovers the original numerator. -/
theorem actualRRUnitRestriction_scalarExtension :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ x : ℂ ⊗[K] (K ⊗[𝓞 K] HO), originalSupportedUnitPointScalarExtension C E σ
      (LinearEquiv.baseChange K ℂ _ _ gU x) =
    originalSupportedCanonicalPointScalarExtension C E O hO σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero]
  | add x y hx hy => rw [LinearEquiv.map_add, LinearEquiv.map_add, hx, hy, LinearEquiv.map_add]
  | tmul z x =>
      induction x using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero]
      | add x y hx hy => rw [TensorProduct.tmul_add, LinearEquiv.map_add, LinearEquiv.map_add, hx, hy, LinearEquiv.map_add]
      | tmul a x =>
          have hq : (originalSupportedUnitQuotientEquiv C E).symm (eU x) =
              (originalSupportedQuotientEquiv C E O).symm x := by
            change ((originalSupportedQuotientEquiv C E O).trans eU).symm (eU x) = _
            rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
          have hg : gU (a ⊗ₜ[𝓞 K] x) = a ⊗ₜ[𝓞 K] eU x := rfl
          rw [LinearEquiv.baseChange_tmul, hg]
          unfold originalSupportedUnitPointScalarExtension originalSupportedCanonicalPointScalarExtension
          rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
          rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
          rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, hq]

omit [IsIntegral E.D] [NumberField K] in
private theorem actualRRUnitRestriction_det_generic {ι V V' W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] [AddCommGroup W] [Module ℂ W]
    [Algebra K ℂ] (bW : Basis ι K V') (eW : (ℂ ⊗[K] V') ≃ₗ[ℂ] W) (g : V ≃ₗ[K] V')
    (b : Basis ι K V) (c c' : Basis ι ℂ W) (hc' : c' = (bW.baseChange ℂ).map eW)
    (hc : ∀ i, c i = eW ((1 : ℂ) ⊗ₜ[K] g (b i))) :
    determinantScalar c c' (LinearEquiv.refl ℂ W) = algebraMap K ℂ (determinantScalar b bW g) := by
  subst hc'
  unfold determinantScalar
  have hfun : (fun i => (LinearEquiv.refl ℂ W) (c i)) = fun i => eW ((1 : ℂ) ⊗ₜ[K] g (b i)) :=
    funext hc
  rw [hfun]
  exact imageDensity_det_baseChange_map bW eW (fun i => g (b i))

private theorem actualRRUnitRestriction_pointDeterminant :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    determinantScalar ((bO).reindex (finCongr (actualRRUnitRestriction_rank C E))) bU
      (LinearEquiv.refl ℂ _) = σ (actualRRUnitRestrictionDeterminant C E) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r := finCongr (actualRRUnitRestriction_rank C E)
  let b := (pO).basis.reindex r
  have hv (i : Fin (pU).rank) :
      ((bO).reindex r) i =
      originalSupportedUnitPointScalarExtension C E σ ((1 : ℂ) ⊗ₜ[K] gU (b i)) := by
    have hs := actualRRUnitRestriction_scalarExtension C E σ ((1 : ℂ) ⊗ₜ[K] b i)
    rw [LinearEquiv.baseChange_tmul] at hs
    have hb : b i = (pO).basis (r.symm i) := Basis.reindex_apply _ _ _
    rw [hs, hb, Basis.reindex_apply]
    unfold originalSupportedCanonicalPointBasis
    rw [Basis.map_apply, Basis.baseChange_apply]
  exact actualRRUnitRestriction_det_generic (pU).basis
    (originalSupportedUnitPointScalarExtension C E σ) gU b _ _ rfl hv

variable [IsIntegral C.X]

omit [IsIntegral C.X] [IsIntegral E.D] [NumberField K] in
private theorem actualRRUnitRestriction_index_generic {α : Type} (i1 i2 : Fintype α) {n m : ℕ}
    (h1 : n = @Fintype.card α i1) (h2 : m = @Fintype.card α i2) (a : Fin n) (b : Fin m)
    (hab : a.val = b.val) :
    ((finCongr h1).trans (@Fintype.equivFin α i1).symm) a =
      ((finCongr h2).trans (@Fintype.equivFin α i2).symm) b := by
  cases Subsingleton.elim i1 i2
  subst h1
  subst h2
  cases a
  cases b
  simp only at hab
  subst hab
  rfl

omit [IsIntegral C.X] [IsIntegral E.D] [NumberField K] in
/-- Generic frame comparison: reindex, identify the evaluations, precompose. -/
private theorem actualRRUnitRestriction_frame_generic'
    {V Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    {n m : ℕ} (bV : Basis (Fin n) ℂ V) (bW : Basis (Fin m) ℂ V)
    (rowsV : Basis (Fin n) ℂ Z) (rowsW : Basis (Fin m) ℂ Z) (r : Fin n ≃ Fin m)
    (lV lW : V →ₗ[ℂ] Z) (x : ℂ)
    (hrows : rowsV.reindex r = rowsW) (hl : lV = lW)
    (hx : determinantScalar (bV.reindex r) bW (LinearEquiv.refl ℂ V) = x) :
    ‖(LinearMap.toMatrix bV rowsV lV).det‖ = ‖x‖ * ‖(LinearMap.toMatrix bW rowsW lW).det‖ := by
  subst hx hl hrows
  rw [← actualRRFrameDeterminant_reindex bV rowsV r lV]
  have hp := actualRRFrameDeterminant_precompose (bV.reindex r) bW (rowsV.reindex r)
    (LinearEquiv.refl ℂ V) lV
  rw [LinearEquiv.refl_toLinearMap, LinearMap.comp_id] at hp
  exact hp

set_option maxHeartbeats 4000000 in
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
  rw [actualRRRestrictionUnitFrameNorm_eq_det]
  unfold actualRRDatumRestrictionFrameNorm actualRRSupportFrameMetricMatrix
    actualRRRestrictionUnitMetricMatrix
  refine actualRRUnitRestriction_frame_generic' _ _ _ _
    (finCongr (actualRRUnitRestriction_rank C E)) _ _ _ ?_ ?_
    (actualRRUnitRestriction_pointDeterminant C E σ)
  · apply Basis.eq_of_apply_eq
    intro i
    simp only [Basis.reindex_apply, Equiv.symm_symm]
    refine congrArg _ ?_
    unfold actualRRSupportFramePointIndex actualRRRestrictionUnitPointIndexEquiv
    exact actualRRUnitRestriction_index_generic _ _ _ _ _ _ rfl
  · apply LinearMap.ext
    intro x
    funext j
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, actualRRSupportWeightedEvaluation_apply]
    unfold actualRRRestrictionUnitMetricEvaluationEquiv
    rw [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
      actualRRRestrictionPointEvaluationEquiv_apply]
    rw [show dCoeff (dO (primeHorizontalOriginalPoint C E σ j)) = 1 from rfl, Complex.ofReal_one, div_one]
end Point

variable [IsIntegral C.X]


/-- Unit degree zero is proved in the ORIGINAL canonical numerator and unit
frames; no unit-lattice trivialization or normalization premise is used. -/
theorem actualRRDatumRestrictionDegree_unit :
    actualRRDatumRestrictionDegree C E O hO
      (fun w => (unitDatum% actualRRUnitPointGreenDatum) C w.embedding) = 0 := by
  have hf := actualRRUnitRestriction_finite C E
  have hp (w : InfinitePlace K) := actualRRDatumRestrictionFrameNorm_unit C E w.embedding
  have hd (w : InfinitePlace K) : ‖w.embedding (actualRRUnitRestrictionDeterminant C E)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr (actualRRUnitRestrictionDeterminant_ne_zero C E))
  simp only [actualRRDatumRestrictionDegree]
  simp_rw [hp, Real.log_mul (hd _) (ne_of_gt (actualRRRestrictionUnitFrameNorm_pos C E _)),
    add_sub_cancel_right, InfinitePlace.norm_embedding_eq]
  exact sub_eq_zero.mpr hf
end ArithCoh.Faltings.RiemannRochConstruction
