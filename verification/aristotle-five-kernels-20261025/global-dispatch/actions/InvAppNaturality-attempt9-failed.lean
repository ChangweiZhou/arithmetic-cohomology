import GateASourceLineOverlapRestriction
import Iut.SourceFaithful.Algebra.SectionConjugation
import GateASourceLineCoordinateBridge

/-! SOURCE ONLY. Naturality of actual overlap sections through a commuting
square of original open immersions. The square is proved for the source;
no pulled-cocycle or global comparison equality is taken as an input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateASourceLineInvAppNaturality
section Square
variable {U V X Y : LocallyRingedSpace.{u}}
  (a : V ⟶ Y) (b : U ⟶ X) (f : Y ⟶ X) (g : V ⟶ U)
  [LocallyRingedSpace.IsOpenImmersion a] [LocallyRingedSpace.IsOpenImmersion b]
  (hs : a ≫ f = g ≫ b)

abbrev imageTop (i : U ⟶ X) [LocallyRingedSpace.IsOpenImmersion i] :=
  GateAOpenImmersionSectionKernel.imageTop i

include g hs in
private theorem image_le_preimage : imageTop a ≤ (Opens.map f.base).obj (imageTop b) := by
  intro y hy
  change y ∈ Set.image a.base Set.univ at hy
  obtain ⟨v, _, rfl⟩ := hy
  change f.base (a.base v) ∈ Set.image b.base Set.univ
  exact ⟨g.base v, Set.mem_univ _,
    (congrArg (fun t : V ⟶ X => t.base v) hs).symm⟩

/-- Apply the VERIFIED section square, retaining the actual square input. -/
theorem invApp_square :
    PresheafedSpace.IsOpenImmersion.invApp b.toHom ⊤ ≫
        f.c.app (op (imageTop b)) ≫
          Y.presheaf.map (homOfLE (image_le_preimage a b f g hs)).op =
      LocallyRingedSpace.Γ.map g.op ≫
        PresheafedSpace.IsOpenImmersion.invApp a.toHom ⊤ :=
  GateAOpenImmersionSectionKernel.invApp_square a b f g hs
end Square

/-- Entire categorical/coordinate conversion is discharged generically,
BEFORE specializing the expensive original closure and formal chain. -/
private theorem categorical_coordinate_cancellation
    {A C E F : CommRingCat.{u}} {B G : Type u} [CommRing B] [CommRing G]
    (gn : A ≃+* B) (gm : C ≃+* G) (jn : A ≅ E) (jm : C ≅ F) (f : A ⟶ C) :
    (jn.inv ≫ f ≫ jm.hom).hom =
      (gm.symm.trans jm.commRingCatIsoToRingEquiv).toRingHom.comp
        (((gm.toRingHom.comp f.hom).comp gn.symm.toRingHom).comp
          (gn.symm.trans jn.commRingCatIsoToRingEquiv).symm.toRingHom) := by
  change (jm.commRingCatIsoToRingEquiv.toRingHom.comp f.hom).comp
    jn.commRingCatIsoToRingEquiv.symm.toRingHom = _
  exact (Iut.SourceFaithful.SectionConjugation.cancel_coordinates gn gm
    jn.commRingCatIsoToRingEquiv jm.commRingCatIsoToRingEquiv f.hom).symm

open GateASourceLineNodePullback GateASourceLineOverlapSquare
  GateASourceLineOverlapRestriction GateASourceConstTower.Actual
  GateASourceLineCoordinateBridge
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw

/-- Immediate original application: canonical lift_fac gives the section
square for the SAME original level map and completed overlap. -/
def originalInvAppSquare (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) := by
  letI : LocallyRingedSpace.IsOpenImmersion (sourceOverlap D w htwo hw m i) :=
    GateASourceEtaLevelLine.overlapMap_open ((T D w htwo hw).R m)
      ((T D w htwo hw).I m) ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m) i
  letI : LocallyRingedSpace.IsOpenImmersion (sourceOverlap D w htwo hw n i) :=
    GateASourceEtaLevelLine.overlapMap_open ((T D w htwo hw).R n)
      ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i
  exact invApp_square (sourceOverlap D w htwo hw m i) (sourceOverlap D w htwo hw n i)
    (sourceLevel D w htwo hw n m h) (canonicalOverlapRestriction D w htwo hw n m h i)
    (canonicalOverlapRestriction_fac D w htwo hw n m h i).symm

private theorem cancel_section_square {A B C D : CommRingCat.{u}}
    (en : A ≅ B) (em : C ≅ D) (r : B ⟶ D) (g : A ⟶ C)
    (hs : en.hom ≫ r = g ≫ em.hom) : r = en.inv ≫ g ≫ em.hom := by
  rw [← cancel_epi en.hom]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hs

local instance originalCoordinateAdic (n : ℕ+) :
    IsAdicRing (GateARootChainGlue.Jx ((actualTower D w htwo hw).R n)
      ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)) :=
  GateASourceEtaLevelLine.overlapAdic ((actualTower D w htwo hw).R n)
    ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
    ((actualTower D w htwo hw).q_mem n)

local instance originalOverlapOpen (n : ℕ+) (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (sourceOverlap D w htwo hw n i) :=
  GateASourceEtaLevelLine.overlapMap_open ((T D w htwo hw).R n)
    ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i

local instance originalInvAppIso (n : ℕ+) (i : ULift.{u} ℤ) :
    IsIso (LocallyRingedSpace.IsOpenImmersion.invApp (sourceOverlap D w htwo hw n i) ⊤) := by
  change IsIso (PresheafedSpace.IsOpenImmersion.invApp (sourceOverlap D w htwo hw n i).toHom ⊤)
  exact GateAOpenImmersionSectionKernel.invApp_isIso _ _

/-- The literal f.c map followed by restriction to the actual original
overlap image, with its inclusion DERIVED from lift_fac. -/
def originalDirectSectionMap (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :=
  (sourceLevel D w htwo hw n m h).c.app (op (imageTop (sourceOverlap D w htwo hw n i))) ≫
    (sourceChain D w htwo hw m).presheaf.map
      (homOfLE (image_le_preimage (sourceOverlap D w htwo hw m i)
        (sourceOverlap D w htwo hw n i) (sourceLevel D w htwo hw n m h)
        (canonicalOverlapRestriction D w htwo hw n m h i)
        (canonicalOverlapRestriction_fac D w htwo hw n m h i).symm)).op

/-- Actual direct section pullback is the canonical overlap restriction's
Gamma map conjugated by the genuine original open-chart isomorphisms. -/
theorem originalDirectSectionMap_eq (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ULift.{u} ℤ) :
    originalDirectSectionMap D w htwo hw n m h i =
      (asIso (LocallyRingedSpace.IsOpenImmersion.invApp
        (sourceOverlap D w htwo hw n i) ⊤)).inv ≫
      LocallyRingedSpace.Γ.map (canonicalOverlapRestriction D w htwo hw n m h i).op ≫
      (asIso (LocallyRingedSpace.IsOpenImmersion.invApp
        (sourceOverlap D w htwo hw m i) ⊤)).hom :=
  cancel_section_square _ _ _ _ (originalInvAppSquare D w htwo hw n m h i)

private theorem overlapSectionsEquiv_factor (n : ℕ+) (i : ULift.{u} ℤ) :
    overlapSectionsEquiv D w htwo hw n i =
      (globalSectionsEquiv (GateASourceEtaLevelLine.overlapIdeal
        ((T D w htwo hw).R n) ((T D w htwo hw).I n)
        ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n))).symm.trans
      (GateAOpenImmersionSectionKernel.sectionRingEquiv
        (sourceOverlap D w htwo hw n i) ⊤) := rfl

/-- Actual raw f.c/restriction agrees with the previously constructed
intrinsic overlap map; the compatibility is proved, never supplied. -/
theorem originalDirectSectionMap_eq_intrinsic (n m : ℕ+) (h : (n : ℕ) ∣ m)
    (i : ULift.{u} ℤ) :
    (originalDirectSectionMap D w htwo hw n m h i).hom =
      intrinsicSectionMap D w htwo hw n m h i := by
  letI : IsIso (LocallyRingedSpace.IsOpenImmersion.invApp
      (sourceOverlap D w htwo hw n i) ⊤) := originalInvAppIso D w htwo hw n i
  letI : IsIso (LocallyRingedSpace.IsOpenImmersion.invApp
      (sourceOverlap D w htwo hw m i) ⊤) := originalInvAppIso D w htwo hw m i
  rw [originalDirectSectionMap_eq, intrinsicSectionMap_coordinates]
  simp only [overlapSectionsEquiv_coordinates]
  let An : CommRingCat := (overlapSpace D w htwo hw n).presheaf.obj (op ⊤)
  let Am : CommRingCat := (overlapSpace D w htwo hw m).presheaf.obj (op ⊤)
  let En : CommRingCat := (sourceChain D w htwo hw n).presheaf.obj
    (op (imageTop (sourceOverlap D w htwo hw n i)))
  let Em : CommRingCat := (sourceChain D w htwo hw m).presheaf.obj
    (op (imageTop (sourceOverlap D w htwo hw m i)))
  let Bn : Type u := GateARootChainGlue.Ax ((actualTower D w htwo hw).R n)
    ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
  let Bm : Type u := GateARootChainGlue.Ax ((actualTower D w htwo hw).R m)
    ((actualTower D w htwo hw).I m) ((actualTower D w htwo hw).q m)
  let gn : An ≃+* Bn := globalSectionsEquiv (GateARootChainGlue.Jx
    ((actualTower D w htwo hw).R n) ((actualTower D w htwo hw).I n)
    ((actualTower D w htwo hw).q n))
  let gm : Am ≃+* Bm := globalSectionsEquiv (GateARootChainGlue.Jx
    ((actualTower D w htwo hw).R m) ((actualTower D w htwo hw).I m)
    ((actualTower D w htwo hw).q m))
  let en : An ≅ En := @asIso CommRingCat _ _ _
    (LocallyRingedSpace.IsOpenImmersion.invApp (sourceOverlap D w htwo hw n i) ⊤)
    (originalInvAppIso D w htwo hw n i)
  let em : Am ≅ Em := @asIso CommRingCat _ _ _
    (LocallyRingedSpace.IsOpenImmersion.invApp (sourceOverlap D w htwo hw m i) ⊤)
    (originalInvAppIso D w htwo hw m i)
  let f : An ⟶ Am := LocallyRingedSpace.Γ.map
    (canonicalOverlapRestriction D w htwo hw n m h i).op
  have hg := categorical_coordinate_cancellation
    (A := An) (C := Am) (E := En) (F := Em) (B := Bn) (G := Bm) gn gm en em f
  simpa only [gn, gm, en, em, f, GateAOpenImmersionSectionKernel.sectionRingEquiv,
    LocallyRingedSpace.Γ_map_op, LocallyRingedSpace.IsOpenImmersion.invApp] using hg

/-- The LITERAL original quadratic transition now satisfies the actual
pulled-cocycle equation, with quotient m/n retained. -/
theorem originalDirect_quadraticTransition (n m : ℕ+) (h : (n : ℕ) ∣ m)
    (i : ULift.{u} ℤ) :
    (originalDirectSectionMap D w htwo hw n m h i).hom
      (GateASourceEtaLevelLine.quadraticTransition ((T D w htwo hw).R n)
        ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i) =
    (GateASourceEtaLevelLine.quadraticTransition ((T D w htwo hw).R m)
      ((T D w htwo hw).I m) ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m) i) ^
      ((m : ℕ)/(n : ℕ)) := by
  rw [originalDirectSectionMap_eq_intrinsic]
  exact intrinsicSectionMap_quadraticTransition D w htwo hw n m h i

end Iut.SourceFaithful.GateASourceLineInvAppNaturality
#print axioms Iut.SourceFaithful.GateASourceLineInvAppNaturality.invApp_square
#print axioms Iut.SourceFaithful.GateASourceLineInvAppNaturality.originalInvAppSquare

#print axioms Iut.SourceFaithful.GateASourceLineInvAppNaturality.originalDirectSectionMap_eq_intrinsic
#print axioms Iut.SourceFaithful.GateASourceLineInvAppNaturality.originalDirect_quadraticTransition
