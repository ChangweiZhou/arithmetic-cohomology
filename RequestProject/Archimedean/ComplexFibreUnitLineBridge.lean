module

public import RequestProject.Archimedean.AlgebraicFibres
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Faltings G0a: the genuine unit line under the original complex-fibre base change

The canonical arrow from the base-changed unit sheaf to the complex-fibre
unit sheaf is constructed on the original geometric pullback. This file makes
NO assertion that the arrow is an isomorphism: the generic Mathlib lemma
requires an unavailable finality assumption, so the G0a sheaf-level equivalence
remains an explicit, independent proof obligation.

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

end ArithCoh.Archimedean
