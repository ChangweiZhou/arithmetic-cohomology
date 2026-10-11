module

public import RequestProject.Faltings.Calculus.TopologicalOpensFinal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Faltings 1984 §3: the actual structure sheaf and its unit section

The original complex-fibre structure sheaf is an actual sheaf of modules.
Its pullback along an actual morphism of schemes is canonically isomorphic
to the structure sheaf of the source. The canonical unit is constructed as
the global sheaf section corresponding to the identity morphism.

These statements are geometric, not identities of an arbitrary family
of scalars. They do not claim the Arakelov metric on omega: its residual
norm requires the normalized Green kernel.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ArithCoh.Faltings.Calculus

/-- Base change of the actual structure sheaf along a morphism of schemes.
The missing finality instance is now a proved theorem of opens, rather
than an axiom or a false global instance. -/
noncomputable def schemePullbackStructureSheafIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  letI : (TopologicalSpace.Opens.map f.base).Final :=
    opensMap_final f.base
  letI : IsIso (C := SheafOfModules X.ringCatSheaf)
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := inferInstance
  exact asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)

/-- The actual global unit section of O_X, not an external section
supplied through a bundle-data interface. -/
noncomputable def structureSheafUnitSection (X : Scheme.{0}) :
    (SheafOfModules.unit X.ringCatSheaf).sections :=
  (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
    (𝟙 (SheafOfModules.unit X.ringCatSheaf))

/-- The genuine pulled-back unit section in f*O_Y. -/
noncomputable def pulledStructureSheafUnitSection
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    ((Scheme.Modules.pullback f).obj
      (SheafOfModules.unit Y.ringCatSheaf)).sections :=
  SheafOfModules.sectionsMap
    (schemePullbackStructureSheafIso f).inv
    (structureSheafUnitSection X)

end ArithCoh.Faltings.Calculus
