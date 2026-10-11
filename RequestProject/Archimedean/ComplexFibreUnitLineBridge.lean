module

public import RequestProject.Archimedean.AlgebraicFibres
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Faltings G0a: the genuine unit line under the original complex-fibre base change

An algebraically trivial line must first be identified with the actual
structure sheaf on the original complex fibre. This is a necessary prerequisite
for a canonical global unit section and its norm-one scalar Hermitian metric.

The source is exactly the original sheaf pullback used by complexLine,
not a newly supplied trivialization or a free metric witness.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (sigma : K →+* ℂ)

/-- The original complex base change of O_X is canonically O_(X_sigma).
No analytic metric, frame or spectral theorem is assumed here. -/
noncomputable def complexFibrePullbackUnitIso :
    complexLine C sigma (SheafOfModules.unit C.X.ringCatSheaf) ≅
      SheafOfModules.unit (complexFibre C sigma).ringCatSheaf := by
  change
    (Scheme.Modules.pullback (complexFibreι C sigma)).obj
        (SheafOfModules.unit C.X.ringCatSheaf) ≅
      SheafOfModules.unit (complexFibre C sigma).ringCatSheaf
  exact asIso
    (SheafOfModules.pullbackObjUnitToUnit
      (complexFibreι C sigma).toRingCatSheafHom)

end ArithCoh.Archimedean
