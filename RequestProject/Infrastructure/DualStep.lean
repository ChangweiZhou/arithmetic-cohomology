import RequestProject.Infrastructure.LineDual

/-!
# Dualizing a decomposition of lines

General infrastructure over a commutative ring `k`. From `e : A ≃ B ⊗ G` for lines `A`, `B`, `G`,
`dualStep e : B^∨ ≃ A^∨ ⊗ G`. Its inverse is the canonical pairing map
`dualStepMap e : ψ ⊗ g ↦ (b ↦ ψ(e⁻¹(b ⊗ g)))` (`dualStepMap_tmul`), which involves no choice. It
is an isomorphism once `e` matches generators (`dualStep_gen`).
-/

noncomputable section

open Module TensorProduct

namespace ArithCoh.Infrastructure

variable {k : Type*} [CommRing k]
variable {ι κ ν A B G : Type*} [Unique ι] [Unique κ] [Unique ν] [AddCommMonoid A] [Module k A]
  [AddCommMonoid B] [Module k B] [AddCommMonoid G] [Module k G]

/-- **The canonical map** `A^∨ ⊗ G → B^∨`, `ψ ⊗ g ↦ (b ↦ ψ(e⁻¹(b ⊗ g)))`. -/
def dualStepMap (e : A ≃ₗ[k] B ⊗[k] G) : Module.Dual k A ⊗[k] G →ₗ[k] Module.Dual k B :=
  TensorProduct.lift
    { toFun := fun ψ =>
        { toFun := fun g => ψ ∘ₗ e.symm.toLinearMap ∘ₗ (TensorProduct.mk k B G).flip g
          map_add' := fun g g' => by ext b; simp
          map_smul' := fun c g => by ext b; simp }
      map_add' := fun ψ ψ' => by ext g b; simp
      map_smul' := fun c ψ => by ext g b; simp }

@[simp] lemma dualStepMap_tmul (e : A ≃ₗ[k] B ⊗[k] G) (ψ : Module.Dual k A) (g : G) (b : B) :
    dualStepMap e (ψ ⊗ₜ g) b = ψ (e.symm (b ⊗ₜ g)) := rfl

variable (bA : Basis ι k A) (bB : Basis κ k B) (bG : Basis ν k G)

lemma dualStepMap_basis (e : A ≃ₗ[k] B ⊗[k] G)
    (he : e (bA default) = bB default ⊗ₜ bG default) :
    dualStepMap e (bA.coord default ⊗ₜ bG default) = bB.coord default := by
  refine bB.ext fun i => ?_
  rw [dualStepMap_tmul, Subsingleton.elim i default, ← he, LinearEquiv.symm_apply_apply,
    Basis.coord_apply, Basis.coord_apply, Basis.repr_self, Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_same]

/-- **`B^∨ ≃ A^∨ ⊗ G`**, the inverse of `dualStepMap e`. -/
def dualStep (e : A ≃ₗ[k] B ⊗[k] G) (he : e (bA default) = bB default ⊗ₜ bG default) :
    Module.Dual k B ≃ₗ[k] Module.Dual k A ⊗[k] G :=
  (LinearEquiv.ofLinear (dualStepMap e)
    (lineEquiv bB.dualBasis (bA.dualBasis.tensorProduct bG)).toLinearMap
    (by
      refine bB.dualBasis.ext fun i => ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, lineEquiv_apply, Basis.tensorProduct_apply,
        Basis.coe_dualBasis, Basis.coe_dualBasis, LinearMap.id_apply, Subsingleton.elim i default]
      exact dualStepMap_basis bA bB bG e he)
    (by
      refine (bA.dualBasis.tensorProduct bG).ext fun i => ?_
      rw [LinearMap.comp_apply, Basis.tensorProduct_apply, Basis.coe_dualBasis,
        Subsingleton.elim i.1 default, Subsingleton.elim i.2 default, LinearMap.id_apply,
        dualStepMap_basis bA bB bG e he, LinearEquiv.coe_coe, ← Basis.coe_dualBasis,
        lineEquiv_apply, Basis.tensorProduct_apply, Basis.coe_dualBasis]
      rfl)).symm

lemma dualStep_symm (e : A ≃ₗ[k] B ⊗[k] G) (he : e (bA default) = bB default ⊗ₜ bG default) :
    ((dualStep bA bB bG e he).symm : Module.Dual k A ⊗[k] G →ₗ[k] Module.Dual k B) =
      dualStepMap e := by
  rw [dualStep, LinearEquiv.symm_symm]; rfl

/-- **`dualStep` on generators**: `b^∨ ↦ a^∨ ⊗ g`. -/
theorem dualStep_gen (e : A ≃ₗ[k] B ⊗[k] G) (he : e (bA default) = bB default ⊗ₜ bG default) :
    dualStep bA bB bG e he (bB.coord default) = bA.coord default ⊗ₜ bG default := by
  rw [← dualStepMap_basis bA bB bG e he]
  change dualStep bA bB bG e he ((dualStep bA bB bG e he).symm _) = _
  rw [LinearEquiv.apply_symm_apply]

/-- `dualStep_gen` with the dual bases. -/
theorem dualStep_gen' (e : A ≃ₗ[k] B ⊗[k] G) (he : e (bA default) = bB default ⊗ₜ bG default) :
    dualStep bA bB bG e he (bB.dualBasis default) = bA.dualBasis default ⊗ₜ bG default := by
  rw [Basis.coe_dualBasis, Basis.coe_dualBasis]; exact dualStep_gen bA bB bG e he

end ArithCoh.Infrastructure
