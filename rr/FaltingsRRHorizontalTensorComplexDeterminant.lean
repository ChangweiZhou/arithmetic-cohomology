import FaltingsRRHorizontalRestrictionIsoDegree

/-! SOURCE ONLY / UNCOMPILED. The exact two finite injection maps after the
original canonical scalar extensions. Their complex determinants are the
embeddings of the SAME arithmetic determinant scalars. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open scoped Classical TensorProduct BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Existing determinant/base-change application, retaining both original
complex scalar-extension maps. -/
private theorem actualRRFrameScalarExtension_det
    {K V W V' W' : Type} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    {n : ℕ} (bV : Basis (Fin n) K V) (bW : Basis (Fin n) K W)
    (eV : (ℂ ⊗[K] V) ≃ₗ[ℂ] V') (eW : (ℂ ⊗[K] W) ≃ₗ[ℂ] W') (e : V ≃ₗ[K] W) :
    determinantScalar ((bV.baseChange ℂ).map eV) ((bW.baseChange ℂ).map eW)
      (eV.symm.trans ((LinearEquiv.baseChange K ℂ _ _ e).trans eW)) =
      algebraMap K ℂ (determinantScalar bV bW e) := by
  have h := imageDensity_det_baseChange_map bW eW (fun i => e (bV i))
  change ((bW.baseChange ℂ).map eW).det (fun i =>
    eW ((LinearEquiv.baseChange K ℂ _ _ e) (eV.symm (((bV.baseChange ℂ).map eV) i)))) = _
  simp only [Basis.map_apply, Basis.baseChange_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.baseChange_tmul]
  exact h

private theorem actualRRBasisScalarExtension_reindex
    {K V V' : Type} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module ℂ V']
    {n m : ℕ} (b : Basis (Fin n) K V) (r : Fin n ≃ Fin m)
    (e : (ℂ ⊗[K] V) ≃ₗ[ℂ] V') :
    (((b.reindex r).baseChange ℂ).map e) = ((b.baseChange ℂ).map e).reindex r := by
  ext i
  simp only [Basis.map_apply, Basis.reindex_apply, Basis.baseChange_apply]

/-- Two actual point maps with the same diagonal factor have this literal
frame determinant equation. The caller proves the point formula using the
original sheaf map; this is just toMatrix and determinant multiplication. -/
theorem actualRRPointFrameDeterminant_scalar
    {V W J : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [Fintype J] [DecidableEq J] {n : ℕ}
    (bV : Basis (Fin n) ℂ V) (bW : Basis (Fin n) ℂ W) (idx : Fin n ≃ J)
    (e : V ≃ₗ[ℂ] W) (lV : V →ₗ[ℂ] (J → ℂ)) (lW : W →ₗ[ℂ] (J → ℂ))
    (m : J → ℂ) (h : ∀ x j, lW (e x) j = m j * lV x j) :
    ‖determinantScalar bV bW e‖ *
      ‖(LinearMap.toMatrix bW ((Pi.basisFun ℂ J).reindex idx.symm) lW).det‖ =
    (∏ j : J, ‖m j‖) *
      ‖(LinearMap.toMatrix bV ((Pi.basisFun ℂ J).reindex idx.symm) lV).det‖ := by
  let rows := (Pi.basisFun ℂ J).reindex idx.symm
  let B := LinearMap.toMatrix bV rows lV
  have hm : LinearMap.toMatrix bV rows (lW.comp e.toLinearMap) =
      Matrix.diagonal (fun i => m (idx i)) * B := by
    ext i k
    simp only [LinearMap.toMatrix_apply, Basis.repr_reindex_apply,
      Pi.basisFun_repr, Equiv.symm_symm, LinearMap.comp_apply,
      Matrix.diagonal_mul, B, rows]
    exact h _ _
  have hd := actualRRFrameDeterminant_precompose bV bW rows e lW
  rw [hm, actualRRFrameDeterminant_diagonal] at hd
  rw [Equiv.prod_comp idx (fun j => ‖m j‖)] at hd
  exact hd.symm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) (σ : K →+* ℂ)
local notation "LM" => sheafTensor L M
local notation "hLM" => sheafTensor_locallyRankOne L M hL hM
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Qσ[" N "]" => HR (baseHom (complexFibreMap C σ))
  (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0
local macro "tensorFiniteRank%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRHorizontalNormTensorFinite
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-- Exact right-map complex realization, with the original UNIT extension. -/
def actualRRNormTensorRightComplexEquiv : Qσ[M] ≃ₗ[ℂ] Qσ[O] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (originalSupportedCanonicalPointScalarExtension C E M hM σ).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _ (actualRRNormTensorRightGenericEquiv C E L M hL hM)).trans
      (originalSupportedUnitPointScalarExtension C E σ))
def actualRRNormTensorProductComplexEquiv : Qσ[LM] ≃ₗ[ℂ] Qσ[L] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (originalSupportedCanonicalPointScalarExtension C E LM hLM σ).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _ (actualRRNormTensorProductGenericEquiv C E L M hL hM)).trans
      (originalSupportedCanonicalPointScalarExtension C E L hL σ))

include hL in
theorem actualRRNormTensorRightRank :
    (originalSupportedCanonicalDetData C E M hM).rank = (originalSupportedUnitDetData C E).rank :=
  (tensorFiniteRank% actualRRNormTensorRight_rank) C E L M hL hM
theorem actualRRNormTensorProductRank :
    (originalSupportedCanonicalDetData C E LM hLM).rank =
      (originalSupportedCanonicalDetData C E L hL).rank :=
  (tensorFiniteRank% actualRRNormTensorProduct_rank) C E L M hL hM

theorem actualRRNormTensorRightComplex_determinant :
    determinantScalar ((originalSupportedCanonicalPointBasis C E M hM σ).reindex
        (finCongr (actualRRNormTensorRightRank C E L M hL hM)))
      (originalSupportedUnitPointBasis C E σ)
      (actualRRNormTensorRightComplexEquiv C E L M hL hM σ) =
    σ (actualRRNormTensorRightDeterminant C E L M hL hM) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simpa only [actualRRNormTensorRightComplexEquiv, actualRRNormTensorRightDeterminant,
    originalSupportedCanonicalPointBasis, originalSupportedUnitPointBasis,
    actualRRBasisScalarExtension_reindex] using
      actualRRFrameScalarExtension_det
        ((originalSupportedCanonicalDetData C E M hM).basis.reindex
          (finCongr (actualRRNormTensorRightRank C E L M hL hM)))
        (originalSupportedUnitDetData C E).basis
        (originalSupportedCanonicalPointScalarExtension C E M hM σ)
        (originalSupportedUnitPointScalarExtension C E σ)
        (actualRRNormTensorRightGenericEquiv C E L M hL hM)

theorem actualRRNormTensorProductComplex_determinant :
    determinantScalar ((originalSupportedCanonicalPointBasis C E LM hLM σ).reindex
        (finCongr (actualRRNormTensorProductRank C E L M hL hM)))
      (originalSupportedCanonicalPointBasis C E L hL σ)
      (actualRRNormTensorProductComplexEquiv C E L M hL hM σ) =
    σ (actualRRNormTensorProductDeterminant C E L M hL hM) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simpa only [actualRRNormTensorProductComplexEquiv, actualRRNormTensorProductDeterminant,
    originalSupportedCanonicalPointBasis, actualRRBasisScalarExtension_reindex] using
      actualRRFrameScalarExtension_det
        ((originalSupportedCanonicalDetData C E LM hLM).basis.reindex
          (finCongr (actualRRNormTensorProductRank C E L M hL hM)))
        (originalSupportedCanonicalDetData C E L hL).basis
        (originalSupportedCanonicalPointScalarExtension C E LM hLM σ)
        (originalSupportedCanonicalPointScalarExtension C E L hL σ)
        (actualRRNormTensorProductGenericEquiv C E L M hL hM)
end ArithCoh.Faltings.RiemannRochConstruction
