module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Sheaf
public import RequestProject.SheafCohomology.AbelianSheafExt
public import RequestProject.BaseLinear.SheafAction

/-! Exact original cohomology maps and scalar-action carriers, extracted from
broad coefficient and projective-finiteness facades. -/

/- The `H'map`, `SheafRAction`, `SheafRAction.h'Module`, `RH` carrier and instances
are defined in `RequestProject.BaseLinear.SheafAction` (identical definitions);
imported above to avoid duplicates. This module adds only `H'mapR`. -/

@[expose] public section
noncomputable section
universe w v u' u
namespace ArithCoh.SheafCoh
open CategoryTheory Opposite TopologicalSpace GrothendieckTopology Abelian Limits

variable {X : TopCat.{u}}

section LinearMaps
variable {R : Type u} [CommRing R]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

section Maps

variable {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρF : SheafRAction R F) (ρG : SheafRAction R G)

/-- A morphism of sheaves commuting with the `R`-actions induces an `R`-linear map on sheaf
cohomology. -/
def H'mapR (ψ : F ⟶ G) (hψ : ∀ r, ρF.act r ≫ ψ = ψ ≫ ρG.act r) (q : ℕ) (U : Opens X) :
    RH ρF q U →ₗ[R] RH ρG q U where
  toFun := H'map ψ q U
  map_add' := map_add _
  map_smul' r x := by
    change H'map ψ q U (H'map (ρF.act r) q U x) = H'map (ρG.act r) q U (H'map ψ q U x)
    rw [← H'map_comp, ← H'map_comp, hψ]

lemma H'mapR_apply (ψ : F ⟶ G) (hψ : ∀ r, ρF.act r ≫ ψ = ψ ≫ ρG.act r) (q : ℕ) (U : Opens X)
    (x : RH ρF q U) : H'mapR ρF ρG ψ hψ q U x = H'map ψ q U x := rfl

end Maps

end LinearMaps
end ArithCoh.SheafCoh
