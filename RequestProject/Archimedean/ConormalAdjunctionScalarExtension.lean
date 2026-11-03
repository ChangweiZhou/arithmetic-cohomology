import RequestProject.Archimedean.TopExteriorScalarExtension
import RequestProject.Archimedean.ConormalAdjunctionNormalization
import RequestProject.Archimedean.SplitCotangentBaseChange
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
Scalar extension of the normalized conormal tensor adjunction. The original
injection and quotient are basechanged literally. Their exactness is obtained
from the original splitting, without a flatness assumption. The source map
uses the canonical exterior wedge map, canonical dual base change and the
canonical distribution of scalar extension over the tensor product.
-/

noncomputable section
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {R S N M Q : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] {n : ℕ}

private def dualScalarExtensionMap {V : Type*} [AddCommGroup V] [Module R V] :
    (S ⊗[R] Module.Dual R V) →ₗ[S] Module.Dual S (S ⊗[R] V) :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : S →ₗ[S] S).smulRight (Module.Dual.baseChange S))

private theorem dualScalarExtensionMap_tmul {V : Type*}
    [AddCommGroup V] [Module R V] (s t : S) (φ : Module.Dual R V) (v : V) :
    dualScalarExtensionMap (R := R) (S := S) (s ⊗ₜ[R] φ) (t ⊗ₜ[R] v) =
      s * (algebraMap R S (φ v) * t) := by
  change s • ((Module.Dual.baseChange S φ) (t ⊗ₜ[R] v)) = _
  simp only [Module.Dual.baseChange_apply_tmul, Algebra.smul_def,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Canonical covariant dual base change, then the inverse of the actual
exterior scalar-extension comparison in its argument. -/
def topExteriorDualScalarExtension (b : Module.Basis (Fin n) R N) :
    (S ⊗[R] Module.Dual R (ExteriorAlgebra.exteriorPower R n N)) →ₗ[S]
      Module.Dual S (ExteriorAlgebra.exteriorPower S n (S ⊗[R] N)) :=
  (topExteriorScalarExtension (S := S) b).symm.toLinearMap.dualMap.comp
    (dualScalarExtensionMap (R := R) (S := S))

theorem topExteriorDualScalarExtension_eval
    (b : Module.Basis (Fin n) R N) (s : S)
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N))
    (w : ExteriorAlgebra.exteriorPower R n N) :
    topExteriorDualScalarExtension (S := S) b (s ⊗ₜ[R] φ)
      (topExteriorScalarExtension (S := S) b ((1 : S) ⊗ₜ[R] w)) =
      s * algebraMap R S (φ w) := by
  simp only [topExteriorDualScalarExtension, LinearMap.comp_apply,
    LinearMap.dualMap_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [dualScalarExtensionMap_tmul, mul_one]

theorem topExteriorDualScalarExtension_basis_eval
    (b : Module.Basis (Fin n) R N) (s : S)
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N)) :
    topExteriorDualScalarExtension (S := S) b (s ⊗ₜ[R] φ)
      (exteriorPower.ιMulti S n (b.baseChange S)) =
      s * algebraMap R S (φ (exteriorPower.ιMulti R n b)) := by
  have hb : exteriorPower.ιMulti S n (b.baseChange S) =
      topExteriorScalarExtension (S := S) b
        ((1 : S) ⊗ₜ[R] exteriorPower.ιMulti R n b) := by
    rw [topExteriorScalarExtension_tmul_wedge, one_smul]
    congr 1
    funext j
    exact Module.Basis.baseChange_apply S b j
  rw [hb, topExteriorDualScalarExtension_eval]

variable (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)
  (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)
  (q : Module.Basis (Fin 1) R Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)

/-- The named normalized adjunction of the literal basechanged split sequence. -/
def scalarExtendedConormalAdjunction :
    (Module.Dual S (ExteriorAlgebra.exteriorPower S n (S ⊗[R] N)) ⊗[S]
      ExteriorAlgebra.exteriorPower S (n + 1) (S ⊗[R] M)) ≃ₗ[S] (S ⊗[R] Q) :=
  conormalTensorAdjunction (f.baseChange S) (b.baseChange S) (g.baseChange S)
    (splitCotangentBaseChange_exact f g e hf he)
    (splitCotangentBaseChange_surjective g e he)
    (q.baseChange S) (splitCotangentBaseChange e)
    (splitCotangentBaseChange_injection f e hf)
    (splitCotangentBaseChange_quotient g e he)

/-- The canonical source comparison for scalar extension of adjunction. -/
def scalarExtendedAdjunctionSource :
    (S ⊗[R] (Module.Dual R (ExteriorAlgebra.exteriorPower R n N) ⊗[R]
      ExteriorAlgebra.exteriorPower R (n + 1) M)) →ₗ[S]
    (Module.Dual S (ExteriorAlgebra.exteriorPower S n (S ⊗[R] N)) ⊗[S]
      ExteriorAlgebra.exteriorPower S (n + 1) (S ⊗[R] M)) :=
  (TensorProduct.map (topExteriorDualScalarExtension (S := S) b)
    (topExteriorScalarExtension (S := S) (conormalAdaptedBasis b q e)).toLinearMap).comp
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S
        (Module.Dual R (ExteriorAlgebra.exteriorPower R n N))
        (ExteriorAlgebra.exteriorPower R (n + 1) M)).toLinearMap

theorem scalarExtendedAdjunctionSource_tmul
    (s : S) (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N))
    (w : ExteriorAlgebra.exteriorPower R (n + 1) M) :
    scalarExtendedAdjunctionSource (S := S) b q e (s ⊗ₜ[R] (φ ⊗ₜ[R] w)) =
      topExteriorDualScalarExtension (S := S) b (s ⊗ₜ[R] φ) ⊗ₜ[S]
        topExteriorScalarExtension (S := S) (conormalAdaptedBasis b q e)
          ((1 : S) ⊗ₜ[R] w) := rfl

include hf he in
theorem conormalTensorAdjunction_scalarExtension_lift
    (s : S) (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N)) (x : M) :
    scalarExtendedConormalAdjunction (S := S) f b g q e hf he
      (scalarExtendedAdjunctionSource (S := S) b q e
        (s ⊗ₜ[R] (φ ⊗ₜ[R]
          exteriorPower.ιMulti R (n + 1) (Fin.snoc (fun j => f (b j)) x)))) =
      s ⊗ₜ[R] conormalTensorAdjunction f b g hExact hg q e hf he
        (φ ⊗ₜ[R] exteriorPower.ιMulti R (n + 1)
          (Fin.snoc (fun j => f (b j)) x)) := by
  rw [scalarExtendedAdjunctionSource_tmul,
    topExteriorScalarExtension_tmul_wedge, one_smul]
  have hw : (fun j : Fin (n + 1) =>
      (1 : S) ⊗ₜ[R] (Fin.snoc (α := fun _ : Fin (n + 1) => M)
        (fun k : Fin n => f (b k)) x j)) =
      Fin.snoc (α := fun _ : Fin (n + 1) => S ⊗[R] M)
        (fun j : Fin n => f.baseChange S (b.baseChange S j)) ((1 : S) ⊗ₜ[R] x) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
  rw [hw]
  change conormalTensorAdjunction _ _ _ _ _ _ _ _ _ _ = _
  rw [conormalTensorAdjunction_lift, topExteriorDualScalarExtension_basis_eval,
    LinearMap.baseChange_tmul, conormalTensorAdjunction_lift]
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, one_mul,
    TensorProduct.tmul_smul, Algebra.smul_def, mul_comm]

include hf he in
/-- Scalar extension commutes with the original normalized adjunction map on
all elements, not just on a selected frame. -/
theorem conormalTensorAdjunction_scalarExtension :
    (scalarExtendedConormalAdjunction (S := S) f b g q e hf he).toLinearMap.comp
      (scalarExtendedAdjunctionSource (S := S) b q e) =
    (conormalTensorAdjunction f b g hExact hg q e hf he).toLinearMap.baseChange S := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s z
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add z z' hz hz' =>
    simp only [TensorProduct.tmul_add, map_add, hz, hz']
  | tmul φ w =>
    obtain ⟨y, hy⟩ := (conormalWedgeEquiv f b g hExact hg q e hf he).surjective w
    obtain ⟨x, rfl⟩ := hg y
    rw [conormalWedgeEquiv_apply] at hy
    subst w
    exact conormalTensorAdjunction_scalarExtension_lift
      f b g hExact hg q e hf he s φ x

end ArithCoh.Archimedean
