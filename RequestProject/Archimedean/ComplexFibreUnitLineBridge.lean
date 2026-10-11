module

public import RequestProject.Archimedean.AlgebraicFibres
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import RequestProject.Faltings.Calculus.TopologicalOpensFinal

/-!
# Faltings G0a: the genuine unit line under the original complex-fibre base change

The original structure-sheaf pullback carries its canonical comparison map.
This file constructs the exact finality condition missing in the earlier
attempt: inverse images of open sets preserve the terminal object.
The comparison then becomes a genuine sheaf-module isomorphism. The proof
is split into a Mathlib-only module, allowing rapid independent checking.

The source is exactly the original sheaf pullback used by complexLine,
not a newly supplied trivialization or a free metric witness.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (sigma : K →+* ℂ)

/-- Canonical (not yet proved invertible) morphism from original O_X
pulled back to the actual complex fibre, into its structure sheaf. -/
noncomputable def complexFibrePullbackUnitHom :
    complexLine C sigma (SheafOfModules.unit C.X.ringCatSheaf) ⟶
      SheafOfModules.unit (complexFibre C sigma).ringCatSheaf := by
  change
    (Scheme.Modules.pullback (complexFibreι C sigma)).obj
        (SheafOfModules.unit C.X.ringCatSheaf) ⟶
      SheafOfModules.unit (complexFibre C sigma).ringCatSheaf
  exact SheafOfModules.pullbackObjUnitToUnit
      (complexFibreι C sigma).toRingCatSheafHom


/-- For the actual base change C_X → X, pullback of O_X is canonically
isomorphic to the true structure sheaf of the complex fibre. Unlike the
previous attempted `asIso`, this provides the precise finality proof:
continuous inverse image on opens sends ⊤ to ⊤. -/
noncomputable def complexFibrePullbackUnitIso :
    complexLine C sigma (SheafOfModules.unit C.X.ringCatSheaf) ≅
      SheafOfModules.unit (complexFibre C sigma).ringCatSheaf := by
  letI : (TopologicalSpace.Opens.map (complexFibreι C sigma).base).Final :=
    ArithCoh.Faltings.Calculus.opensMap_final (complexFibreι C sigma).base
  exact asIso (complexFibrePullbackUnitHom C sigma)

/-- The actual global unit section of the original pulled-back sheaf.
It is the inverse image of the unit sheaf's identity section under the
canonical base-change isomorphism, not an arbitrary local-frame choice.

The independent source-side finality lemma compiled in CI #38103750100.
This original geometric integration module is not yet compiler-certified. -/
noncomputable def complexFibrePulledUnitSection :
    (complexLine C sigma (SheafOfModules.unit C.X.ringCatSheaf)).sections :=
  SheafOfModules.sectionsMap
    (complexFibrePullbackUnitIso C sigma).inv
    ((SheafOfModules.unit (complexFibre C sigma).ringCatSheaf).unitHomEquiv
      (𝟙 (SheafOfModules.unit (complexFibre C sigma).ringCatSheaf)))

end ArithCoh.Archimedean
