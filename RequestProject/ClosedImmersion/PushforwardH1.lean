module

public import RequestProject.ClosedImmersion.ExactPushforward
public import RequestProject.Curves.H1CokerCore

/-! Degree-one vanishing under the original closed-embedding direct image.
The proof pushes an actual injective presentation. Its section map at an open
is literally the original section map at the inverse-image open. -/

@[expose] public section
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace ArithCoh.ClosedImmersion
open ArithCoh.SheafCoh

local instance (X : TopCat.{u}) : Abelian (X.Sheaf AddCommGrpCat.{u}) :=
  inferInstanceAs (Abelian (CategoryTheory.Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}))

variable {X Y : TopCat.{u}}
  [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})]
  [EnoughInjectives (X.Sheaf AddCommGrpCat.{u})]

/-- Closed direct image preserves degree-one vanishing, by the actual
injective presentation and its unchanged inverse-image section map. -/
theorem pushforwardAb_H1_subsingleton (f : X ⟶ Y) (hf : IsClosedEmbedding f)
    (F : X.Sheaf AddCommGrpCat.{u}) (U : Opens Y)
    (hF : Subsingleton (F.H' 1 ((Opens.map f).obj U))) :
    Subsingleton (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F).H' 1 U) := by
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
    (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  haveI := pushforwardAb_preservesFiniteColimits f hf
  haveI := pushforwardAb_preservesInjectiveObjects f
  have hT : (S.map (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)).ShortExact :=
    hS.map_of_exact _
  haveI : Injective (S.map (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)).X₂ := by
    change Injective ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj
      (Injective.under F))
    infer_instance
  apply H1_subsingleton_of_surjective hT U
  change Function.Surjective (S.g.val.app (op ((Opens.map f).obj U)))
  exact sections_g_surjective_of_H1_subsingleton hS ((Opens.map f).obj U) hF

end ArithCoh.ClosedImmersion
