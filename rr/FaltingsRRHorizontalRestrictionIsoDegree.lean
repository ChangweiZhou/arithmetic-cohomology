import FaltingsRRHorizontalRestrictionIsoFinite
import FaltingsRRHorizontalFrameDeterminant

/-! SOURCE ONLY / UNCOMPILED. Literal point-data pullback along an arithmetic
sheaf iso has invariant actual canonical restriction degree. The finite and
complex determinant changes use the SAME original H0 iso and cancel. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Archimedean
open scoped Classical BigOperators TensorProduct
local macro "isoDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
local notation "dCoord" => (isoDatum% ActualRRPointGreenDatum.coordinate)
local notation "dCoeff" => (isoDatum% ActualRRPointGreenDatum.coefficient)
local notation "dCoeffPos" => (isoDatum% ActualRRPointGreenDatum.coefficient_pos)

/-- Simultaneous reindexing retains the literal frame determinant norm. -/
theorem actualRRFrameDeterminant_reindex
    {V Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    {n m : ℕ} (bV : Basis (Fin n) ℂ V) (bZ : Basis (Fin n) ℂ Z)
    (r : Fin n ≃ Fin m) (l : V →ₗ[ℂ] Z) :
    ‖(LinearMap.toMatrix (bV.reindex r) (bZ.reindex r) l).det‖ =
      ‖(LinearMap.toMatrix bV bZ l).det‖ := by
  have h : LinearMap.toMatrix (bV.reindex r) (bZ.reindex r) l =
      Matrix.reindex r r (LinearMap.toMatrix bV bZ l) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Basis.reindex_apply,
      Basis.repr_reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [h, Matrix.det_reindex_self]

/-- Generic frame-norm change along an equivalence and a reindexing. -/
private theorem actualRRFrameNorm_iso_generic
    {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    {n m : ℕ} (bV : Basis (Fin n) ℂ V) (bW : Basis (Fin m) ℂ W)
    (rowsV : Basis (Fin n) ℂ Z) (rowsW : Basis (Fin m) ℂ Z) (r : Fin n ≃ Fin m)
    (hrows : rowsV.reindex r = rowsW) (lV : V →ₗ[ℂ] Z) (lW : W →ₗ[ℂ] Z)
    (g : V ≃ₗ[ℂ] W) (hl : lV = lW.comp g.toLinearMap) :
    ‖(LinearMap.toMatrix bV rowsV lV).det‖ =
      ‖determinantScalar (bV.reindex r) bW g‖ * ‖(LinearMap.toMatrix bW rowsW lW).det‖ := by
  have hre := actualRRFrameDeterminant_reindex bV rowsV r lV
  rw [hrows, hl, actualRRFrameDeterminant_precompose (bV.reindex r) bW rowsW g] at hre
  rw [hl, ← hre]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M) (e : N ≅ M)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E

section OnePlace
variable (σ : K →+* ℂ)
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local instance : Fintype J := Fintype.ofFinite _
local notation "Qσ[" L "]" => HR (baseHom (complexFibreMap C σ))
  (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ L)) 0
variable (d : ∀ q : ComplexRationalPoint C σ, (isoDatum% ActualRRPointGreenDatum) C σ M q)
local notation "dN" => actualRRDatumPullback C e σ d
local notation "bN" => originalSupportedCanonicalPointBasis C E N hN σ
local notation "bM" => originalSupportedCanonicalPointBasis C E M hM σ
local notation "eσ" => actualRRRestrictionIsoComplexEquiv C E N M hN hM e σ

private theorem actualRRRestrictionIso_weightedEvaluation :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (actualRRSupportWeightedEvaluation C E σ N
      (fun j => dCoord (dN (primeHorizontalOriginalPoint C E σ j)))
      (fun j => dCoeff (dN (primeHorizontalOriginalPoint C E σ j)))
      (fun j => dCoeffPos (dN (primeHorizontalOriginalPoint C E σ j)))).toLinearMap =
    (actualRRSupportWeightedEvaluation C E σ M
      (fun j => dCoord (d (primeHorizontalOriginalPoint C E σ j)))
      (fun j => dCoeff (d (primeHorizontalOriginalPoint C E σ j)))
      (fun j => dCoeffPos (d (primeHorizontalOriginalPoint C E σ j)))).toLinearMap.comp
        (eσ).toLinearMap := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearMap.ext
  intro x
  funext j
  rw [LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe, actualRRSupportWeightedEvaluation_apply]
  obtain ⟨y, rfl⟩ := (originalSupportedCanonicalPointScalarExtension C E N hN σ).surjective x
  have h := actualRRRestrictionCanonicalPoint_ambient C E σ N M hN hM e.hom j y
  have heσ : eσ (originalSupportedCanonicalPointScalarExtension C E N hN σ y) =
      originalSupportedCanonicalPointScalarExtension C E M hM σ
        ((((ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).map e.hom) 0).baseChange K).baseChange ℂ) y) := by
    unfold actualRRRestrictionIsoComplexEquiv
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
    rfl
  rw [heσ, h]
  rfl

/-- The source datum is the actual pullback coordinate, so the frame change
is derived from the actual naturality square, not postulated as an isometry. -/
theorem actualRRDatumRestrictionFrameNorm_iso :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRDatumRestrictionFrameNorm C E N hN σ dN =
      ‖σ (actualRRRestrictionIsoDeterminant C E N M hN hM e)‖ *
        actualRRDatumRestrictionFrameNorm C E M hM σ d := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r := finCongr (actualRRRestrictionIso_rank C E N M hN hM e)
  let cN := fun j => dCoord (dN (primeHorizontalOriginalPoint C E σ j))
  let wN := fun j => dCoeff (dN (primeHorizontalOriginalPoint C E σ j))
  let hwN := fun j => dCoeffPos (dN (primeHorizontalOriginalPoint C E σ j))
  let cM := fun j => dCoord (d (primeHorizontalOriginalPoint C E σ j))
  let wM := fun j => dCoeff (d (primeHorizontalOriginalPoint C E σ j))
  let hwM := fun j => dCoeffPos (d (primeHorizontalOriginalPoint C E σ j))
  have hidx : ∀ i, actualRRSupportFramePointIndex C E σ N hN cN wN hwN (r.symm i) =
      actualRRSupportFramePointIndex C E σ M hM cM wM hwM i := by
    intro i
    simp only [actualRRSupportFramePointIndex, Equiv.trans_apply]
    rfl
  unfold actualRRDatumRestrictionFrameNorm actualRRSupportFrameMetricMatrix
  rw [← actualRRRestrictionIsoComplex_determinant C E N M hN hM e σ]
  refine actualRRFrameNorm_iso_generic _ _ _ _ r ?_ _ _ eσ
    (actualRRRestrictionIso_weightedEvaluation C E N M hN hM e σ d)
  apply Basis.eq_of_apply_eq
  intro i
  simp only [Basis.reindex_apply, Equiv.symm_symm]
  exact congrArg _ (hidx i)
end OnePlace

/-- Arithmetic-iso transport for the SAME canonical restriction degree and
actual pulled point datum. All normalization scalars cancel place by place. -/
theorem actualRRDatumRestrictionDegree_iso
    (d : ∀ (w : InfinitePlace K) (q : ComplexRationalPoint C w.embedding),
      (isoDatum% ActualRRPointGreenDatum) C w.embedding M q) :
    actualRRDatumRestrictionDegree C E N hN
      (fun w => actualRRDatumPullback C e w.embedding (d w)) =
    actualRRDatumRestrictionDegree C E M hM d := by
  have hf := actualRRRestrictionIso_finite_defect C E N M hN hM e
  have hs : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
        (actualRRDatumRestrictionFrameNorm C E N hN w.embedding
          (actualRRDatumPullback C e w.embedding (d w))) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log
        (‖w.embedding (actualRRRestrictionIsoDeterminant C E N M hN hM e)‖ *
          actualRRDatumRestrictionFrameNorm C E M hM w.embedding (d w)) :=
    Finset.sum_congr rfl (fun w _ =>
      congrArg (fun x : ℝ => (w.mult : ℝ) * Real.log x)
        (actualRRDatumRestrictionFrameNorm_iso C E N M hN hM e w.embedding (d w)))
  have hd (w : InfinitePlace K) : ‖w.embedding (actualRRRestrictionIsoDeterminant C E N M hN hM e)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr
      (actualRRRestrictionIsoDeterminant_ne_zero C E N M hN hM e))
  simp only [Real.log_mul (hd _) (ne_of_gt (actualRRDatumRestrictionFrameNorm_pos C E M hM _ _)),
    mul_add, Finset.sum_add_distrib] at hs
  simp only [InfinitePlace.norm_embedding_eq] at hs
  simp only [actualRRDatumRestrictionDegree, mul_sub, Finset.sum_sub_distrib]
  linarith [hf, hs]
end ArithCoh.Faltings.RiemannRochConstruction
