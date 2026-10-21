import Mathlib.LinearAlgebra.DFinsupp

noncomputable section
set_option autoImplicit false
namespace FaltingsDirectEquivLikeAlias
variable {R S : Type*} [Semiring R] [Semiring S] (ρ : R →+* S)
  {ρ' : S →+* R} [RingHomInvPair ρ ρ'] [RingHomInvPair ρ' ρ]
  (M M₂ : Type*) [AddCommMonoid M] [AddCommMonoid M₂]
  [Module R M] [Module S M₂]

/-- Only the two official instance owners, with compact abstract carriers. -/
theorem eq :
    (DFinsupp.instEquivLikeLinearEquiv (σ' := ρ') ρ M M₂ :
      EquivLike (M ≃ₛₗ[ρ] M₂) M M₂) =
    (LinearEquiv.instEquivLike (σ := ρ) (σ' := ρ') :
      EquivLike (M ≃ₛₗ[ρ] M₂) M M₂) := rfl

/-- The diagnosed coercion, explicitly through its DFinsupp instance. -/
theorem dfinsupp_apply (e : M ≃ₛₗ[ρ] M₂) (x : M) :
    @DFunLike.coe (M ≃ₛₗ[ρ] M₂) M (fun _ => M₂)
      (@EquivLike.toFunLike (M ≃ₛₗ[ρ] M₂) M M₂
        (DFinsupp.instEquivLikeLinearEquiv (σ' := ρ') ρ M M₂)) e x =
      e.toFun x := rfl

/-- The same exact map and input through the canonical instance. -/
theorem linearEquiv_apply (e : M ≃ₛₗ[ρ] M₂) (x : M) :
    @DFunLike.coe (M ≃ₛₗ[ρ] M₂) M (fun _ => M₂)
      (@EquivLike.toFunLike (M ≃ₛₗ[ρ] M₂) M M₂
        (LinearEquiv.instEquivLike (σ := ρ) (σ' := ρ'))) e x =
      e.toFun x := rfl
end FaltingsDirectEquivLikeAlias
#print axioms FaltingsDirectEquivLikeAlias.eq
#print axioms FaltingsDirectEquivLikeAlias.dfinsupp_apply
#print axioms FaltingsDirectEquivLikeAlias.linearEquiv_apply
