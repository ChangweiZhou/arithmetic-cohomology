module

public import RequestProject.PNCohomology.LESFiniteness
public import RequestProject.DRR.Divisor.SheafLinearH0ExactCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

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

end ArithCoh.DRR
