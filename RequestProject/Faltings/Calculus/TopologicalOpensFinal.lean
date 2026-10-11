module

public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Inverse image on opens is final

This independent, Mathlib-only lemma supplies the *exact* missing finality
instance in Mathlib's `SheafOfModules.pullbackObjUnitToUnit` isomorphism.
It compiles WITHOUT ANY RequestProject geometry import. The domain category
of opens has terminal object ⊤, and continuous inverse image preserves ⊤.
Consequently all structured arrows into the inverse-image functor admit
a common cocone in ⊤.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ArithCoh.Faltings.Calculus

/-- Pullback of open sets along any continuous map of spaces is a final
functor. This is the source-side prerequisite for pullback of the unit sheaf. -/
theorem opensMap_final {X Y : TopCat} (f : X ⟶ Y) :
    (TopologicalSpace.Opens.map f).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro U
    exact ⟨⊤, ⟨TopologicalSpace.Opens.leMapTop f U⟩⟩
  · intro d c s s'
    exact ⟨⊤, homOfLE le_top, Subsingleton.elim _ _⟩

end ArithCoh.Faltings.Calculus

