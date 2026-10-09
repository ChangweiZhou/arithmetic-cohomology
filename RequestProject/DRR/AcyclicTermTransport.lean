module

public import RequestProject.DRR.InsertionMaps.ExtensionKernelDeterminant
public import RequestProject.DRR.InsertionMaps.DeterminantDataPullback

/-!
# Actual degree-zero transport in transported integral frames

This computes the original normalized cone transport between concentrated
complexes in frames pulled back along the actual integral term equivalence.
Only the empty degree-one determinant is deleted.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v
set_option maxHeartbeats 800000

namespace ArithCoh.DRR.AcyclicModel
open SerreLambda InsertionMaps

variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K]
  {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (e : A ≃ₗ[R] B) (b : IntegralDeterminantData R K B)

/-- The actual generic product map is componentwise base change. -/
theorem genericProdEquiv_degreeZero :
    genericProdEquiv (K := K) (e.prodCongr (LinearEquiv.refl R PUnit.{u + 1})) =
      (baseChangeEquiv (K := K) e).prodCongr
        (LinearEquiv.refl K (K ⊗[R] PUnit.{u + 1})) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    change genericProdEquiv (K := K) (e.prodCongr (LinearEquiv.refl R PUnit.{u + 1}))
      (k ⊗ₜ[R] a,0) = (k ⊗ₜ[R] e a,0)
    simpa only [TensorProduct.tmul_zero,LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply] using genericProdEquiv_tmul (K := K)
        (e.prodCongr (LinearEquiv.refl R PUnit.{u + 1})) k a (0 : PUnit.{u + 1})
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k z
    have hz : z = 0 := Subsingleton.elim _ _
    rw [hz, TensorProduct.tmul_zero]
    exact map_zero _

/-- The ordered cone of a degree-zero isomorphism is exactly its product map. -/
theorem degreeZeroCone :
    orderedIntegralConeSplit
      (termIsoHom (dP := (0 : A →ₗ[R] PUnit.{u + 1}))
        (dQ := (0 : B →ₗ[R] PUnit.{u + 1})) e (LinearEquiv.refl R _) (by simp))
      (termIsoHom_isQuasiIso e (LinearEquiv.refl R _) (by simp))
      (termIsoConeSection e (LinearEquiv.refl R _) (by simp)) =
    e.prodCongr (LinearEquiv.refl R PUnit.{u + 1}) := by
  apply LinearEquiv.ext
  rintro ⟨a,z⟩
  rw [termIsoCone_apply]
  simp

/-- Transported actual integral frames give scalar one, without a free generator. -/
theorem degreeZeroConeScalar :
    integralConeScalar (b.pullback e) (zeroDeterminantData (R := R) (K := K))
      b (zeroDeterminantData (R := R) (K := K))
      (termIsoHom (dP := (0 : A →ₗ[R] PUnit.{u + 1}))
        (dQ := (0 : B →ₗ[R] PUnit.{u + 1})) e (LinearEquiv.refl R _) (by simp))
      (termIsoHom_isQuasiIso e (LinearEquiv.refl R _) (by simp))
      (termIsoConeSection e (LinearEquiv.refl R _) (by simp)) = 1 := by
  unfold integralConeScalar
  rw [degreeZeroCone,genericProdEquiv_degreeZero]
  rw [determinantScalar_fin_prod (b.pullback e).basis
    (zeroDeterminantData (R := R) (K := K)).basis b.basis
    (zeroDeterminantData (R := R) (K := K)).basis rfl rfl]
  simp only [finCongr_refl,Module.Basis.reindex_refl,determinantScalar_refl,mul_one]
  unfold determinantScalar IntegralDeterminantData.pullback
  simp only [baseChangeEquiv]
  rw [show TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e.symm =
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e).symm from by
      exact TensorProduct.AlgebraTensorModule.congr_symm (LinearEquiv.refl K K) e]
  simp only [Module.Basis.map_apply,LinearEquiv.apply_symm_apply]
  exact Module.Basis.det_self b.basis

/-- The original S6 transport in these actual frames deletes only the empty term. -/
theorem degreeZeroTransport (x : (b.lattice : Submodule R K)) :
    concentratedLambdaEquiv b.lattice
      (twoTermDetTransport (b.pullback e) (zeroDeterminantData (R := R) (K := K))
        b (zeroDeterminantData (R := R) (K := K))
        (termIsoHom (dP := (0 : A →ₗ[R] PUnit.{u + 1}))
          (dQ := (0 : B →ₗ[R] PUnit.{u + 1})) e (LinearEquiv.refl R _) (by simp))
        (termIsoHom_isQuasiIso e (LinearEquiv.refl R _) (by simp))
        ((concentratedLambdaEquiv b.lattice).symm x)) = x := by
  apply Subtype.ext
  change (lambdaLatticeEquiv b.lattice (zeroDeterminantData (R := R) (K := K)).lattice
    (twoTermDetTransport (b.pullback e) (zeroDeterminantData (R := R) (K := K))
      b (zeroDeterminantData (R := R) (K := K))
      (termIsoHom (dP := (0 : A →ₗ[R] PUnit.{u + 1}))
        (dQ := (0 : B →ₗ[R] PUnit.{u + 1})) e (LinearEquiv.refl R _) (by simp))
      (termIsoHom_isQuasiIso e (LinearEquiv.refl R _) (by simp))
      ((concentratedLambdaEquiv b.lattice).symm x)) : K) = (x : K)
  rw [ExtensionModel.KernelComparison.transport_coordinate _ _ _ _ _ _
    (termIsoConeSection e (LinearEquiv.refl R _) (by simp)),degreeZeroConeScalar]
  change (-1 : K) ^ 0 * 1 *
    (lambdaLatticeEquiv b.lattice (zeroDeterminantData (R := R) (K := K)).lattice
      ((concentratedLambdaEquiv b.lattice).symm x) : K) = (x : K)
  rw [pow_zero,one_mul,one_mul]
  exact ExtensionModel.concentrated_inverse_coordinate b.lattice x

end ArithCoh.DRR.AcyclicModel
