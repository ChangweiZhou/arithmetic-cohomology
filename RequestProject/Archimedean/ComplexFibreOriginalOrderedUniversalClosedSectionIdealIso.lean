import RequestProject.Archimedean.OriginalClosedImmersionIdealComparison
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCommonCartierAtlas
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceSheafMap
import RequestProject.RelativeCanonical.ConormalSheaf
import RequestProject.Vasiu.IdealSheafModules
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Identify the TRUE original closed-section ideal MODULE with its ideal-sheaf datum

The original smooth family has two actual closed
tautological sections si:B→T and two descriptions
of their genuine ideal MODULE sheaf:
   immersionIdealSheaf si = ker(O_T→si_*O_B)
   si.ker.toModules = ker(O_T→(si.imageι)_*O_{si.image}).

These carriers should be equivalent, but they are
not definitionally the same: si.imageι is the closed
subscheme associated to the ideal datum, whereas si
itself has source B. Equating them by rfl would be
invalid unless the canonical isomorphism B≅si.image
were constructed and transported.

For a genuine closed immersion f:X→Y the pinned
Mathlib theorem ensures f.toImage:X→f.image is an
ISOMORPHISM. We prove the true structure-sheaf
map of any scheme ISOMORPHISM induces an isomorphism
of module sheaves, using bijectivity of all of its
actual affine/ring section maps.

The genuine composition law for original structure
sheaves then transports this equivalence to an
isomorphism between the two ACTUAL ideal-module
kernels above, using kernel.congr and kernelCompMono.

Finally we specialize to BOTH original tautological
sections si, with no artificial algebraic point
data or dependence on a chosen local Cartier frame.
This is the missing normalization bridge between
the global tensor sheaf built from si.ker.toModules
and the true DRR.Divisor.twistDownIdealTensorIso,
whose first factor is immersionIdealSheaf si.

The remaining principal M2a gap is the intrinsic
global original product cocycle compatibility, not
an implicit replacement of one ideal sheaf by
an unrelated isomorphic line.

Source only; no Lean/Lake/CI and no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Canonical TRUE first universal tautological section
ideal-module equivalence, with actual geometric carriers. -/
noncomputable def complexFibreOriginalOrderedFirstIdeal_moduleIso :
    immersionIdealSheaf (complexFibreOriginalOrderedDoubleSectionFirst C σ) ≅
      (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules := by
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleSectionFirst C σ) :=
    complexFibreOriginalOrderedDoubleSectionFirst_isClosed C σ
  exact originalClosedImmersion_idealModulesIso
    (complexFibreOriginalOrderedDoubleSectionFirst C σ)

/-- Canonical TRUE second universal tautological section
ideal-module equivalence, including collision of points. -/
noncomputable def complexFibreOriginalOrderedSecondIdeal_moduleIso :
    immersionIdealSheaf (complexFibreOriginalOrderedDoubleSectionSecond C σ) ≅
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules := by
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleSectionSecond C σ) :=
    complexFibreOriginalOrderedDoubleSectionSecond_isClosed C σ
  exact originalClosedImmersion_idealModulesIso
    (complexFibreOriginalOrderedDoubleSectionSecond C σ)

end ArithCoh.Archimedean
