import FaltingsRRActualResidueJacobian

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Faltings.Calculus
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

private theorem actualIdealInclusion_sections (W : C.X.Opens)
    (s : Γ(immersionIdealSheaf E.ι,W)) :
    (immersionIdealInclusion E.ι).app W s =
      ((immersionIdealSectionsIso E.ι W).hom s : Γ(C.X,W)) := by
  have h : (immersionIdealSectionsIso E.ι W).hom ≫
      ModuleCat.ofHom (RingHom.ker (E.ι.app W).hom).subtype =
      (SheafOfModules.evaluation C.X.ringCatSheaf (op W)).map (immersionIdealInclusion E.ι) := by
    rw [← immersionIdealSectionsIso_inv_inclusion E.ι W,← Category.assoc,
      Iso.hom_inv_id,Category.id_comp]
  exact (CategoryTheory.congr_fun h s).symm

/-- The ORIGINAL Cartier equation is literally the image of its SAME
original ideal-frame section under the actual ideal inclusion. -/
theorem actualResidueCartierEquation_inclusion (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    actualResidueCartierEquation C E k W hW =
      (immersionIdealInclusion E.ι).app W (actualResidueCartierGenerator C E k W hW) := by
  rw [actualResidueCartierEquation_original_section]
  exact (actualIdealInclusion_sections C E W _).symm

end ArithCoh.Faltings.RiemannRochConstruction
