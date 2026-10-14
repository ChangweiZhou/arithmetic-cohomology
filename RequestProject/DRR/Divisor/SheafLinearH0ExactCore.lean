module

public import RequestProject.PNCohomology.SheafLinearLESCore

/-! Existing original H0 injection and remaining Ext exactness identity, without determinant-class imports. -/
@[expose] public noncomputable section
universe u
open CategoryTheory Opposite TopologicalSpace Limits ArithCoh.SheafCoh
namespace ArithCoh.DRR
variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (ρ₁ : SheafRAction R S.X₁) (ρ₂ : SheafRAction R S.X₂)
  (ρ₃ : SheafRAction R S.X₃)
  (hf : ∀ r, ρ₁.act r ≫ S.f = S.f ≫ ρ₂.act r)
  (hg : ∀ r, ρ₂.act r ≫ S.g = S.g ≫ ρ₃.act r)
  (U : Opens X)

include hS in
/-- **`H⁰(U, F₁) → H⁰(U, F₂)` is injective** (`F₁ → F₂` is a monomorphism). -/
theorem H'mapR_f_zero_injective : Function.Injective (H'mapR ρ₁ ρ₂ S.f hf 0 U) := by
  haveI := hS.mono_f
  exact Abelian.Ext.postcomp_mk₀_injective_of_mono _ S.f

/-- **Exactness of `H^q(F₃) → H^{q+1}(F₁) → H^{q+1}(F₂)`.** -/
theorem range_extConnR_eq_ker_H'mapR_f (q : ℕ) :
    LinearMap.range (extConnR hS ρ₁ ρ₂ ρ₃ hf hg q U) =
      LinearMap.ker (H'mapR ρ₁ ρ₂ S.f hf (q + 1) U) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, extConnR_apply, H'mapR_apply, H'map_apply,
      Abelian.Ext.comp_assoc_of_third_deg_zero, ShortComplex.ShortExact.extClass_comp,
      Abelian.Ext.comp_zero]
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS (x : S.X₁.H' (q + 1) U)
      (LinearMap.mem_ker.1 hx) rfl
    exact ⟨y, hy⟩


end ArithCoh.DRR
