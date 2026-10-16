module

public import RequestProject.SheafCohomology.SheafActionCohomologyCore
public import RequestProject.BaseLinear.ExtClassNaturalityCore

/-! Existing original action-compatible Ext connecting map and two exactness identities. -/
@[expose] public noncomputable section
universe u
open CategoryTheory Opposite TopologicalSpace Limits
namespace ArithCoh.SheafCoh
variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (ρ₁ : SheafRAction R S.X₁) (ρ₂ : SheafRAction R S.X₂)
  (ρ₃ : SheafRAction R S.X₃)
  (hf : ∀ r, ρ₁.act r ≫ S.f = S.f ≫ ρ₂.act r)
  (hg : ∀ r, ρ₂.act r ≫ S.g = S.g ≫ ρ₃.act r)

/-- The action of `r` as an endomorphism of the short complex `S`. -/
def shortActHom (r : R) : S ⟶ S where
  τ₁ := ρ₁.act r
  τ₂ := ρ₂.act r
  τ₃ := ρ₃.act r
  comm₁₂ := hf r
  comm₂₃ := hg r

include hf hg in
/-- **The connecting map of the long exact sequence is `R`-linear.** -/
def extConnR (q : ℕ) (U : Opens X) : RH ρ₃ q U →ₗ[R] RH ρ₁ (q + 1) U where
  toFun x := Abelian.Ext.comp (x : S.X₃.H' q U) hS.extClass rfl
  map_add' x y := Abelian.Ext.add_comp _ _ _ _
  map_smul' r x := by
    rw [RingHom.id_apply, RH.smul_def, RH.smul_def, H'map_apply, H'map_apply]
    symm
    have h := extClass_naturality hS hS (shortActHom ρ₁ ρ₂ ρ₃ hf hg r)
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_second_deg_zero]
    exact congrArg (fun e => x.comp e rfl) h

lemma extConnR_apply (q : ℕ) (U : Opens X) (x : RH ρ₃ q U) :
    extConnR hS ρ₁ ρ₂ ρ₃ hf hg q U x = Abelian.Ext.comp (x : S.X₃.H' q U) hS.extClass rfl := rfl

/-- Exactness of `H^q(F₂) → H^q(F₃) → H^{q+1}(F₁)`. -/
theorem range_H'mapR_g_eq_ker_extConnR (q : ℕ) (U : Opens X) :
    LinearMap.range (H'mapR ρ₂ ρ₃ S.g hg q U) =
      LinearMap.ker (extConnR hS ρ₁ ρ₂ ρ₃ hf hg q U) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, extConnR_apply, H'mapR_apply, H'map_apply,
      Abelian.Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass,
      Abelian.Ext.comp_zero]
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS (x : S.X₃.H' q U) rfl hx
    exact ⟨y, hy⟩

include hS in
/-- Exactness of `H^q(F₁) → H^q(F₂) → H^q(F₃)`. -/
theorem range_H'mapR_f_eq_ker_H'mapR_g (q : ℕ) (U : Opens X) :
    LinearMap.range (H'mapR ρ₁ ρ₂ S.f hf q U) = LinearMap.ker (H'mapR ρ₂ ρ₃ S.g hg q U) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, H'mapR_apply, H'mapR_apply, ← H'map_comp, S.zero, H'map_zero]
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS (x : S.X₂.H' q U) hx
    exact ⟨y, hy⟩


end ArithCoh.SheafCoh
