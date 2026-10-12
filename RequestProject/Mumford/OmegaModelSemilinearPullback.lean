module

public import RequestProject.Mumford.NodeCotangentDefect
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Pullback of the original adjunction dualizing model from its ambient
semilinear map and actual conormal equivalence. No frame defines the map;
it is the inverse conormal map tensor alternating-form pullback, followed
by the original dual functional and the scalar-ring equivalence. -/

@[expose] public section
noncomputable section
open TensorProduct
namespace ArithCoh.Mumford
variable {A' A E' E : Type*} [CommRing A'] [CommRing A]
  [AddCommGroup E'] [Module A' E'] [AddCommGroup E] [Module A E]
  (σ : A' ≃+* A) {K' : Submodule A' E'} {K : Submodule A E}
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv σ.symm

variable (F : E' →ₛₗ[σ.toRingHom] E)

/-- Pull back forms along the ambient map and apply `σ.symm` to their values. -/
def alt2SemilinearPullback : Alt2 A E →ₛₗ[σ.symm.toRingHom] Alt2 A' E' where
  toFun α :=
    { toFun := fun v => σ.symm (α (F ∘ v))
      map_update_add' := by
        intro _ v i x y
        simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
      map_update_smul' := by
        intro _ v i c x
        simp only [Function.comp_update, map_smulₛₗ, AlternatingMap.map_update_smul,
          smul_eq_mul, map_mul]
        rw [show σ.symm (σ.toRingHom c) = c from σ.symm_apply_apply c]
      map_eq_zero_of_eq' := by
        intro v i j hij hne
        rw [α.map_eq_zero_of_eq (F ∘ v) (congrArg F hij) hne, map_zero] }
  map_add' α β := by
    ext v
    exact σ.symm.map_add _ _
  map_smul' c α := by
    ext v
    change σ.symm (c * α (F ∘ v)) = σ.symm c * σ.symm (α (F ∘ v))
    exact σ.symm.map_mul _ _

@[simp]
lemma alt2SemilinearPullback_apply (α : Alt2 A E) (v : Fin 2 → E') :
    alt2SemilinearPullback σ F α v = σ.symm (α (F ∘ v)) := rfl

variable (G : K' ≃ₛₗ[σ.toRingHom] K)

/-- The backwards tensor map uses the inverse actual conormal equivalence and form pullback. -/
def omegaModelTensorPullback :
    (K ⊗[A] Alt2 A E) →ₛₗ[σ.symm.toRingHom] (K' ⊗[A'] Alt2 A' E') :=
  TensorProduct.map G.symm (alt2SemilinearPullback σ F)

@[simp]
lemma omegaModelTensorPullback_tmul (k : K) (α : Alt2 A E) :
    omegaModelTensorPullback σ F G (k ⊗ₜ[A] α) =
      G.symm k ⊗ₜ[A'] alt2SemilinearPullback σ F α := rfl

/-- The smaller transport map needs no inverse to the ambient map. -/
def omegaModelSemilinearMap : OmegaModel K' →ₛₗ[σ.toRingHom] OmegaModel K where
  toFun φ := {
    toFun := fun z => σ (φ (omegaModelTensorPullback σ F G z))
    map_add' := by
      intro x y
      simp only [map_add]
    map_smul' := by
      intro a z
      rw [map_smulₛₗ, map_smul]
      change σ (σ.symm a * φ (omegaModelTensorPullback σ F G z)) =
        a * σ (φ (omegaModelTensorPullback σ F G z))
      rw [map_mul, RingEquiv.apply_symm_apply] }
  map_add' φ ψ := by
    apply LinearMap.ext
    intro z
    change σ (φ (omegaModelTensorPullback σ F G z) +
      ψ (omegaModelTensorPullback σ F G z)) =
      σ (φ (omegaModelTensorPullback σ F G z)) +
        σ (ψ (omegaModelTensorPullback σ F G z))
    exact σ.map_add _ _
  map_smul' c φ := by
    apply LinearMap.ext
    intro z
    change σ (c * φ (omegaModelTensorPullback σ F G z)) =
      σ c * σ (φ (omegaModelTensorPullback σ F G z))
    exact σ.map_mul _ _

@[simp]
lemma omegaModelSemilinearMap_apply (φ : OmegaModel K')
    (z : K ⊗[A] Alt2 A E) :
    omegaModelSemilinearMap σ F G φ z =
      σ (φ (omegaModelTensorPullback σ F G z)) := rfl

/-- Literal evaluation of the smaller transport on the image of a conormal tensor factor. -/
@[simp]
lemma omegaModelSemilinearMap_apply_tmul (φ : OmegaModel K')
    (k : K') (α : Alt2 A E) :
    omegaModelSemilinearMap σ F G φ (G k ⊗ₜ[A] α) =
      σ (φ (k ⊗ₜ[A'] alt2SemilinearPullback σ F α)) := by
  rw [omegaModelSemilinearMap_apply, omegaModelTensorPullback_tmul,
    LinearEquiv.symm_apply_apply]

/-- A comparison of the actual tensor generators yields the coordinate
identity after the intrinsic transport has already been constructed. -/
theorem omegaModelSemilinearMap_generator_compare
    (z' : K' ⊗[A'] Alt2 A' E') (z : K ⊗[A] Alt2 A E)
    (hgen : omegaModelTensorPullback σ F G z = z') (φ : OmegaModel K') :
    omegaModelSemilinearMap σ F G φ z = σ (φ z') := by
  rw [omegaModelSemilinearMap_apply, hgen]

/-- If G is the actual restriction of F, the independently constructed
transport respects the original wedge construction on every vector. -/
theorem omegaModelSemilinearMap_wedgeTensor
    (hG : ∀ k : K', (G k : E) = F (k : E')) (e : E') :
    omegaModelSemilinearMap σ F G (wedgeTensor K' e) =
      wedgeTensor K (F e) := by
  apply TensorProduct.ext'
  intro k α
  obtain ⟨k', rfl⟩ := G.surjective k
  rw [omegaModelSemilinearMap_apply_tmul, wedgeTensor_apply,
    alt2SemilinearPullback_apply, RingEquiv.apply_symm_apply,
    wedgeTensor_apply]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact (hG k').symm

end ArithCoh.Mumford
