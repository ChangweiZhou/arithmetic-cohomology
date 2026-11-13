import FaltingsChiInsertion.FaltingsRRActualCompatibleQuotientCoordinate

/-! CHECKED COMPONENT SOURCE. Scalar extension of the original retained
product row, including its independently chosen middle determinant frame. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.ComplexComparison ArithCoh.DRR.InsertionMaps
open ArithCoh.DRR
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension

section Basis
variable {K : Type*} [Field K] [Algebra K ℂ]
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem determinantScalar_complexBaseChange
    (a : Module.Basis ι K V) (b : Module.Basis ι K W) (e : V ≃ₗ[K] W) :
    determinantScalar (a.baseChange ℂ) (b.baseChange ℂ) (baseChangeEquiv (K := ℂ) e) =
      algebraMap K ℂ (determinantScalar a b e) := by
  unfold determinantScalar
  rw [Module.Basis.det_apply, Module.Basis.det_apply]
  have hm : (b.baseChange ℂ).toMatrix
      (fun i => baseChangeEquiv (K := ℂ) e ((a.baseChange ℂ) i)) =
      (b.toMatrix (fun i => e (a i))).map (algebraMap K ℂ) := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, Module.Basis.baseChange_apply,
      baseChangeEquiv, TensorProduct.AlgebraTensorModule.congr_tmul,
      LinearEquiv.refl_apply, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def, mul_one, Matrix.map_apply]
  rw [hm, RingHom.map_det]
  rfl

 theorem productBasis_complexBaseChange {n m : ℕ}
    (a : Module.Basis (Fin n) K V) (b : Module.Basis (Fin m) K W) :
    ((finProdBasis a b).baseChange ℂ).map (TensorProduct.prodRight K ℂ ℂ V W) =
      orderedSumBasis (a.baseChange ℂ) (b.baseChange ℂ) := by
  apply Module.Basis.eq_of_apply_eq
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      finProdBasis_castAdd, TensorProduct.prodRight_tmul, TensorProduct.tmul_zero,
      orderedSumBasis_castAdd]
  · simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      finProdBasis_natAdd, TensorProduct.prodRight_tmul, TensorProduct.tmul_zero,
      orderedSumBasis_natAdd]
end Basis

section OriginalProduct
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/- Only the canonical two-stage tensor/product map; not a comparison choice. -/
def originalComplexProduct :
    complexTerm (R := R) (K := K) (P × Q) ≃ₗ[ℂ]
      complexTerm (R := R) (K := K) P × complexTerm (R := R) (K := K) Q :=
  (baseChangeEquiv (K := ℂ) (TensorProduct.prodRight R K K P Q)).trans
    (TensorProduct.prodRight K ℂ ℂ (K ⊗[R] P) (K ⊗[R] Q))

omit [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K] in
@[simp] theorem originalComplexProduct_tmul (z : ℂ) (a : K) (x : P) (y : Q) :
    originalComplexProduct (z ⊗ₜ[K] (a ⊗ₜ[R] (x,y))) =
      (z ⊗ₜ[K] (a ⊗ₜ[R] x), z ⊗ₜ[K] (a ⊗ₜ[R] y)) := by
  simp only [originalComplexProduct, LinearEquiv.trans_apply, baseChangeEquiv,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.prodRight_tmul]

omit [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K] in
 theorem originalComplexProduct_frame
    (p : IntegralDeterminantData R K P) (q : IntegralDeterminantData R K Q)
    (b : IntegralDeterminantData R K (P × Q)) (h : p.rank + q.rank = b.rank) :
    ((complexTermBasis b).map originalComplexProduct).det
      ((orderedSumBasis (complexTermBasis p) (complexTermBasis q)).reindex (finCongr h)) =
      algebraMap K ℂ (determinantScalar
        ((finProdBasis p.basis q.basis).reindex (finCongr h)) b.basis
          (TensorProduct.prodRight R K K P Q).symm) := by
  have hb :
      (((finProdBasis p.basis q.basis).reindex (finCongr h)).baseChange ℂ).map
        (TensorProduct.prodRight K ℂ ℂ (K ⊗[R] P) (K ⊗[R] Q)) =
      (orderedSumBasis (complexTermBasis p) (complexTermBasis q)).reindex (finCongr h) := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simpa only [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      Module.Basis.reindex_apply, complexTermBasis] using
      congrArg (fun a => a ((finCongr h).symm i))
        (productBasis_complexBaseChange p.basis q.basis)
  rw [← hb, Module.Basis.det_map]
  have hv : (originalComplexProduct.symm ∘
      (fun i => (TensorProduct.prodRight K ℂ ℂ (K ⊗[R] P) (K ⊗[R] Q))
        ((((finProdBasis p.basis q.basis).reindex (finCongr h)).baseChange ℂ) i))) =
      (fun i => baseChangeEquiv (K := ℂ) (TensorProduct.prodRight R K K P Q).symm
        ((((finProdBasis p.basis q.basis).reindex (finCongr h)).baseChange ℂ) i)) := by
    funext i
    simp only [Function.comp_apply, originalComplexProduct, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_apply_apply, baseChangeEquiv]
    rfl
  simpa only [Module.Basis.coe_map, Function.comp_def] using
    (congrArg ((complexTermBasis b).det) hv).trans
      (determinantScalar_complexBaseChange
        ((finProdBasis p.basis q.basis).reindex (finCongr h))
        b.basis (TensorProduct.prodRight R K K P Q).symm)
end OriginalProduct

end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
