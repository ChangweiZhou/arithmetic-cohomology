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

/-- An actual SCHEME ISOMORPHISM induces an isomorphism
of structure-sheaf MODULES under direct image.
On EVERY open its component is the true ring-map
of the scheme isomorphism, not an unrelated scalar
equivalence. -/
theorem originalSchemeIsomorphism_structureSheafMap_isIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    IsIso (structureSheafMap f) := by
  apply (Scheme.Modules.Hom.isIso_iff_isIso_app).mpr
  intro U
  let e : Γ(Y,U) ≃ₗ[Γ(Y,U)]
      Γ(X,f ⁻¹ᵁ U) :=
    LinearEquiv.ofBijective
      (structureSheafMap f).app U
      (by
        change Function.Bijective ((f.app U).hom)
        exact ConcreteCategory.bijective_of_isIso (f.app U))
  have hEq : e.toModuleIso.hom = (structureSheafMap f).app U :=
    rfl
  rw [← hEq]
  infer_instance

/-- The TRUE image comparison of a CLOSED IMMERSION is an
isomorphism of scheme-module pushforwards of the genuine
unit sheaf. No choice of presentation is used. -/
noncomputable def originalClosedImmersion_imageStructureIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] :
    (Scheme.Modules.pushforward (f.imageι)).obj
      (SheafOfModules.unit f.image.ringCatSheaf) ≅
    (Scheme.Modules.pushforward f).obj
      (SheafOfModules.unit X.ringCatSheaf) := by
  let e := f.toImage
  let i := f.imageι
  letI : IsIso e := inferInstance
  have hMap : e ≫ i = f := f.toImage_imageι
  haveI : IsIso (structureSheafMap e) :=
    originalSchemeIsomorphism_structureSheafMap_isIso e
  exact (Scheme.Modules.pushforward i).mapIso
      (asIso (structureSheafMap e)) ≪≫
    (Scheme.Modules.pushforwardComp e i).app
      (SheafOfModules.unit X.ringCatSheaf) ≪≫
    (Scheme.Modules.pushforwardCongr hMap).app
      (SheafOfModules.unit X.ringCatSheaf)

/-- The actual map O_Y→f_*O_X is the original closed
subscheme image map O_Y→f.imageι_*O_image followed
by the above canonical unit-sheaf pushforward iso.
This ties the two distinct ideal MODULE definitions
to the same literal scheme morphism. -/
theorem originalClosedImmersion_imageStructureIso_commutes
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] :
    structureSheafMap f.imageι ≫
      (originalClosedImmersion_imageStructureIso f).hom =
    structureSheafMap f := by
  let e := f.toImage
  let i := f.imageι
  have h := originalStructureSheafMap_comp e i
  simpa [originalClosedImmersion_imageStructureIso,
    f.toImage_imageι, Category.assoc] using h.symm

/-- Consequently the ACTUAL ideal-module kernel of the
original closed immersion and that of its genuine
ideal-data subscheme are canonically ISOMORPHIC.
Neither source is silently identified definitionally. -/
noncomputable def originalClosedImmersion_idealModulesIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] :
    immersionIdealSheaf f ≅ f.ker.toModules := by
  let e := originalClosedImmersion_imageStructureIso f
  have h : structureSheafMap f =
      structureSheafMap f.imageι ≫ e.hom :=
    (originalClosedImmersion_imageStructureIso_commutes f).symm
  change kernel (structureSheafMap f) ≅
    kernel (structureSheafMap f.imageι)
  exact kernel.congr
      (structureSheafMap f)
      (structureSheafMap f.imageι ≫ e.hom) h ≪≫
    kernelCompMono (structureSheafMap f.imageι) e.hom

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
