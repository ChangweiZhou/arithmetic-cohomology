import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
import RequestProject.Archimedean.AlgebraicFibres

/-!
# Original conormal and normal-determinant frames on a geometric refinement

An actual affine open of the complex fibre is supplied together with its
factorization through an original regular-immersion chart. Restriction and
pullback composition then carry the original equation-normalized conormal
frame, and the original inverse-determinant line frame, to that affine open.

The inputs are only geometric maps and their commuting square. No module
frame, determinant comparison, or normalization identity is an input.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (T : CommRingCat.{0})
variable (j : Spec T ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
variable [IsOpenImmersion j]
variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ =
  a ≫ (conormalCover C k).ι)

/-- On the actual geometric refinement, a pulled-back original sheaf is
the pullback of its restriction to the original conormal chart. -/
def refinedOriginalRestrictionIso (M : C.X.Modules) :
    (complexLine C.toProjectiveFlatRelativeCurve σ M).restrict j ≅
      (Scheme.Modules.pullback a).obj (M.restrict (conormalCover C k).ι) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app
      (complexLine C.toProjectiveFlatRelativeCurve σ M) ≪≫
    (Scheme.Modules.pullbackComp j
      (complexFibreι C.toProjectiveFlatRelativeCurve σ)).app M ≪≫
    (Scheme.Modules.pullbackCongr h).app M ≪≫
    (Scheme.Modules.pullbackComp a (conormalCover C k).ι).symm.app M ≪≫
    (Scheme.Modules.pullback a).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (conormalCover C k).ι).symm.app M)

/-- The original equation-normalized conormal frame, pulled back to the
actual refined affine open of the complex fibre. -/
def refinedConormalFrame :
    (complexLine C.toProjectiveFlatRelativeCurve σ
      (immersionConormalSheaf C.embedding)).restrict j ≅
        SheafOfModules.free (R := (Spec T).ringCatSheaf) (Fin C.codimension) :=
  refinedOriginalRestrictionIso C σ T j k a h (immersionConormalSheaf C.embedding) ≪≫
    (Scheme.Modules.pullback a).mapIso (arithmeticConormalFrame C k) ≪≫
    SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom (Fin C.codimension)

/-- The frame of the original inverse-determinant line, pulled back along
the same geometric refinement, with the canonical structure-module unit. -/
def refinedNormalFrame :
    (complexLine C.toProjectiveFlatRelativeCurve σ
      (arithmeticNormalDeterminant C)).restrict j ≅
        SheafOfModules.unit (Spec T).ringCatSheaf :=
  refinedOriginalRestrictionIso C σ T j k a h (arithmeticNormalDeterminant C) ≪≫
    (Scheme.Modules.pullback a).mapIso
      (chartRestrictIso
        (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) k) ≪≫
    pullbackUnitIso a

/-- Entries of the original conormal transition matrix are computed from
the original arithmetic frame coordinates, rather than supplied as data.
Coordinates in chart `l` are expressed in the frame of chart `k`. -/
theorem originalConormalTransition_entry (l : C.regularImmersion.ι)
    (W : C.X.Opens) (hk : W ≤ conormalCover C k) (hl : W ≤ conormalCover C l)
    (u v : Fin C.codimension) :
    frameTransitionMatrix (conormalCover C) (conormalCoordinates C) k l W hk hl u v =
      (conormalCoordinates C k).e W hk
        (((conormalCoordinates C l).e W hl).symm (Pi.single v 1)) u :=
  frameTransitionMatrix_apply (conormalCover C) (conormalCoordinates C) k l W hk hl u v

end ArithCoh.Archimedean
