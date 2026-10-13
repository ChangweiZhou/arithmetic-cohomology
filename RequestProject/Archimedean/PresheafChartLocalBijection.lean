module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public section

/-! A map bijective on every subopen of a genuine open cover is locally
bijective, hence becomes an isomorphism under actual sheafification. -/

open CategoryTheory TopologicalSpace Opposite
namespace ArithCoh.Archimedean

universe u
variable (X : TopCat.{u}) {ι : Type*} (U : ι → Opens X)
  (hU : ∀ x : X, ∃ i, x ∈ U i)
  {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (φ : P ⟶ Q)
  (hφ : ∀ i (W : Opens X), W ≤ U i → Function.Bijective (φ.app (op W)))

include hU hφ

 theorem presheafChart_isLocallyInjective :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) φ := by
  constructor
  intro W s t hst x hx
  obtain ⟨i, hxi⟩ := hU x
  refine ⟨W.unop ⊓ U i, homOfLE inf_le_left, ?_, ⟨hx, hxi⟩⟩
  change P.map (homOfLE inf_le_left).op s = P.map (homOfLE inf_le_left).op t
  apply (hφ i (W.unop ⊓ U i) inf_le_right).injective
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hst]

 theorem presheafChart_isLocallySurjective :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) φ := by
  constructor
  intro W s x hx
  obtain ⟨i, hxi⟩ := hU x
  refine ⟨W ⊓ U i, homOfLE inf_le_left, ?_, ⟨hx, hxi⟩⟩
  exact (hφ i (W ⊓ U i) inf_le_right).surjective
    (Q.map (homOfLE inf_le_left).op s)

 theorem presheafChart_sheafification_isIso :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map φ) := by
  letI := presheafChart_isLocallyInjective X U hU φ hφ
  letI := presheafChart_isLocallySurjective X U hU φ hφ
  exact ((Opens.grothendieckTopology X).W_iff φ).mp
    ((Opens.grothendieckTopology X).W_of_isLocallyBijective φ)

end ArithCoh.Archimedean
