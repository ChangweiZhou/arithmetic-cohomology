import Mathlib.CategoryTheory.Galois.Prorepresentability
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.EpiMono

/-!
# Ordinary paths between genuine Galois-category fiber functors

This is the standard general path-existence theorem needed to construct a
geometric path on the ACTUAL finite-etale category, after the application
has supplied that category's genuine GaloisCategory/FiberFunctor instances.
It is not a replacement category and does not postulate a path, constant
marking, theta evaluation, or arithmetic section square.

The proof uses Mathlib's actual pointed Galois objects and public
pro-representability colimit, plus the finite cofiltered-system theorem.
The specialization must still identify both actual geometric fiber functors
on the SAME connected geometric scheme/category. This file supplies neither
that connectedness nor the affine/base-change/fiber identifications.

Universe scope follows Prorepresentability: both finite-fiber functors take
values in FintypeCat at the hom universe of the genuine category. A later
universe-changing application must use proved equivalences, not an assumed
path. Source-only draft until the fresh scoped compiler/audit passes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace Iut.SourceFaithful.ActualOriginalThetaFiberFunctorPath
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.PreGaloisCategory
open CategoryTheory.PreGaloisCategory.PointedGaloisObject

variable {C : Type u} [Category.{v} C] [GaloisCategory C]
variable (F G : C ⥤ FintypeCat.{v}) [FiberFunctor F]

local notation "F'" => F ⋙ FintypeCat.incl
local notation "G'" => G ⋙ FintypeCat.incl

/-- Public pro-representability with an arbitrary target fiber functor.
This is the existing endEquivSectionsFibers argument with target G instead
of F; no new existence assumption is introduced. -/
def homEquivSectionsFibers :
    (F ⟶ G) ≃ (incl F ⋙ G').sections :=
  let i1 : (F ⟶ G) ≃ (F' ⟶ G') :=
    (FullyFaithful.whiskeringRight
      (FullyFaithful.ofFullyFaithful FintypeCat.incl) C).homEquiv
  let i2 : (F' ⟶ G') ≅ (colimit ((incl F).op ⋙ coyoneda) ⟶ G') :=
    (yoneda.obj G').mapIso
      (colimit.isoColimitCocone ⟨cocone F, isColimit F⟩).op
  let i3 : (colimit ((incl F).op ⋙ coyoneda) ⟶ G') ≅
      limit ((incl F ⋙ G') ⋙ uliftFunctor.{u}) :=
    colimitCoyonedaHomIsoLimit' (incl F) G'
  let i4 : limit (incl F ⋙ G' ⋙ uliftFunctor.{u}) ≃
      ((incl F ⋙ G') ⋙ uliftFunctor.{u}).sections :=
    Types.limitEquivSections (incl F ⋙ (G ⋙ FintypeCat.incl) ⋙ uliftFunctor.{u,v})
  let i5 : ((incl F ⋙ G') ⋙ uliftFunctor.{u}).sections ≃ (incl F ⋙ G').sections :=
    (Types.sectionsEquiv (incl F ⋙ G')).symm
  i1.trans <| i2.toEquiv.trans <| i3.toEquiv.trans <| i4.trans i5

variable [FiberFunctor G]

/-- Actual finite cofiltered compactness constructs a natural transformation
between the two fiber functors. No chosen point/path is a premise. -/
theorem nonempty_hom : Nonempty (F ⟶ G) := by
  classical
  let J := incl F ⋙ G'
  letI : ∀ A : PointedGaloisObject F, Finite (J.obj A) := fun A =>
    (G.obj A.obj).property
  letI : ∀ A : PointedGaloisObject F, Nonempty (J.obj A) := fun A =>
    nonempty_fiber_of_isConnected G A.obj
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system J
  exact ⟨(homEquivSectionsFibers F G).symm ⟨s, hs⟩⟩

/-- Two genuine fiber functors on the same Galois category are isomorphic.
Both directions are constructed above; the existing endomorphism-unit
theorem makes their composites invertible and hence gives the isomorphism. -/
theorem nonempty_iso : Nonempty (F ≅ G) := by
  obtain ⟨f⟩ := nonempty_hom F G
  obtain ⟨g⟩ := nonempty_hom G F
  letI : IsIso (f ≫ g) := FibreFunctor.end_isIso F (f ≫ g)
  letI : IsIso (g ≫ f) := FibreFunctor.end_isIso G (g ≫ f)
  letI : Mono f := mono_of_mono f g
  letI : IsSplitEpi f := IsSplitEpi.mk'
    { section_ := inv (g ≫ f) ≫ g
      id := by simp only [Category.assoc, IsIso.inv_hom_id] }
  letI : IsIso f := isIso_of_mono_of_isSplitEpi f
  exact ⟨asIso f⟩

end Iut.SourceFaithful.ActualOriginalThetaFiberFunctorPath

-- Fresh exhaustive scoped audit is pending the coordinator's compiler slot.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalThetaFiberFunctorPath.homEquivSectionsFibers
#print axioms Iut.SourceFaithful.ActualOriginalThetaFiberFunctorPath.nonempty_hom
#print axioms Iut.SourceFaithful.ActualOriginalThetaFiberFunctorPath.nonempty_iso
