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

/-- Simultaneous reindexing retains the literal frame determinant norm. -/
theorem actualRRFrameDeterminant_reindex
    {V Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    {n m : ℕ} (bV : Basis (Fin n) ℂ V) (bZ : Basis (Fin n) ℂ Z)
    (r : Fin n ≃ Fin m) (l : V →ₗ[ℂ] Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ‖(LinearMap.toMatrix (bV.reindex r) (bZ.reindex r) l).det‖ =
      ‖(LinearMap.toMatrix bV bZ l).det‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h : LinearMap.toMatrix (bV.reindex r) (bZ.reindex r) l =
      Matrix.reindex r r (LinearMap.toMatrix bV bZ l) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Basis.reindex_apply,
      Basis.repr_reindex_apply, Matrix.reindex_apply]
  rw [h, Matrix.det_reindex_self]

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
      (fun j => (dN (primeHorizontalOriginalPoint C E σ j)).coordinate)
      (fun j => (dN (primeHorizontalOriginalPoint C E σ j)).coefficient)
      (fun j => (dN (primeHorizontalOriginalPoint C E σ j)).coefficient_pos)).toLinearMap =
    (actualRRSupportWeightedEvaluation C E σ M
      (fun j => (d (primeHorizontalOriginalPoint C E σ j)).coordinate)
      (fun j => (d (primeHorizontalOriginalPoint C E σ j)).coefficient)
      (fun j => (d (primeHorizontalOriginalPoint C E σ j)).coefficient_pos)).toLinearMap.comp
        (eσ).toLinearMap := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext x j
  simp only [LinearMap.comp_apply, actualRRSupportWeightedEvaluation_apply,
    actualRRDatumPullback, LinearEquiv.trans_apply]
  congr 1
  have h := actualRRRestrictionCanonicalPoint_ambient C E σ N M hN hM e.hom j
    ((originalSupportedCanonicalPointScalarExtension C E N hN σ).symm x)
  simpa only [actualRRRestrictionIsoComplexEquiv, actualRRRestrictionIsoGenericEquiv,
    originalFiniteCokernelGenericEquiv, actualRRRestrictionIsoH0Equiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using h.symm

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
  let cN := fun j => (dN (primeHorizontalOriginalPoint C E σ j)).coordinate
  let wN := fun j => (dN (primeHorizontalOriginalPoint C E σ j)).coefficient
  let hwN := fun j => (dN (primeHorizontalOriginalPoint C E σ j)).coefficient_pos
  let cM := fun j => (d (primeHorizontalOriginalPoint C E σ j)).coordinate
  let wM := fun j => (d (primeHorizontalOriginalPoint C E σ j)).coefficient
  let hwM := fun j => (d (primeHorizontalOriginalPoint C E σ j)).coefficient_pos
  let rowsN := (Pi.basisFun ℂ J).reindex
    (actualRRSupportFramePointIndex C E σ N hN cN wN hwN).symm
  let rowsM := (Pi.basisFun ℂ J).reindex
    (actualRRSupportFramePointIndex C E σ M hM cM wM hwM).symm
  have hrows : rowsN.reindex r = rowsM := by
    ext i j
    change (Pi.basisFun ℂ J)
      (actualRRSupportFramePointIndex C E σ N hN cN wN hwN (r.symm i)) j =
      (Pi.basisFun ℂ J) (actualRRSupportFramePointIndex C E σ M hM cM wM hwM i) j
    congr 2
    apply (Fintype.equivFin J).injective
    apply Fin.ext
    rfl
  have hre := actualRRFrameDeterminant_reindex bN rowsN r
    (actualRRSupportWeightedEvaluation C E σ N cN wN hwN).toLinearMap
  rw [hrows, actualRRRestrictionIso_weightedEvaluation C E N M hN hM e σ d] at hre
  rw [actualRRFrameDeterminant_precompose ((bN).reindex r) bM rowsM eσ,
    actualRRRestrictionIsoComplex_determinant C E N M hN hM e σ] at hre
  exact hre.symm
end OnePlace

/-- Arithmetic-iso transport for the SAME canonical restriction degree and
actual pulled point datum. All normalization scalars cancel place by place. -/
theorem actualRRDatumRestrictionDegree_iso
    (d : ∀ (w : InfinitePlace K) (q : ComplexRationalPoint C w.embedding),
      (isoDatum% ActualRRPointGreenDatum) C w.embedding M q) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRDatumRestrictionDegree C E N hN
      (fun w => actualRRDatumPullback C e w.embedding (d w)) =
    actualRRDatumRestrictionDegree C E M hM d := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hf := actualRRRestrictionIso_finite_defect C E N M hN hM e
  have hs := Finset.sum_congr (s := Finset.univ) (t := Finset.univ) rfl (fun w _ =>
    congrArg (fun x : ℝ => (w.mult : ℝ) * x)
      (congrArg Real.log (actualRRDatumRestrictionFrameNorm_iso C E N M hN hM e w.embedding (d w))))
  have hd (w : InfinitePlace K) : ‖w.embedding (actualRRRestrictionIsoDeterminant C E N M hN hM e)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (map_ne_zero (actualRRRestrictionIsoDeterminant_ne_zero C E N M hN hM e))
  simp only [Real.log_mul (hd _) (ne_of_gt (actualRRDatumRestrictionFrameNorm_pos C E M hM _ _)),
    mul_add, Finset.sum_add_distrib] at hs
  simp only [InfinitePlace.norm_embedding_eq] at hs
  simp only [actualRRDatumRestrictionDegree, mul_sub, Finset.sum_sub_distrib]
  linarith [hf, hs]
end ArithCoh.Faltings.RiemannRochConstruction
