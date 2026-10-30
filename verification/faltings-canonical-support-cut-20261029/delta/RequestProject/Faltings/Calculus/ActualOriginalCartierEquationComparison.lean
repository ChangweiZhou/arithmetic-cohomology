import RequestProject.Faltings.Calculus.ActualOriginalResidueFrames
import RequestProject.Faltings.Calculus.ImmersionIdealAffineModule

/-! SAME original Cartier ideal inclusion and Jacobian of the actual
canonical tensor metric. Reuse exact original definitions and lift-independence
proof;immediate consumer is canonical native metric→original residue Gram. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SerreLambda
open ArithCoh.Faltings.Calculus ArithCoh.DRR.Divisor
open ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

def actualResidueCartierNativeBasis (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    Module.Basis Unit Γ(C.X,W) (RingHom.ker (E.ι.app W).hom) :=
  (Module.Basis.singleton Unit Γ(C.X,W)).map
    (((ArithCoh.SerreLambda.lineInverseOriginalCoordinates (immersionIdealSheaf E.ι)
      E.cartier k.2.2).e W (hW.trans inf_le_right)).symm.trans
        (immersionIdealSectionsIso E.ι W).toLinearEquiv)

/-- Literal scalar equation of the original ideal, with its original frame. -/
def actualResidueCartierEquation (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) : Γ(C.X,W) :=
  ((actualResidueCartierNativeBasis C E k W hW) () : Γ(C.X,W))

theorem actualResidueCartierEquation_original_section (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    actualResidueCartierEquation C E k W hW =
      (((immersionIdealSectionsIso E.ι W).toLinearEquiv
        (actualResidueCartierGenerator C E k W hW)) : Γ(C.X,W)) := by
  simp only [actualResidueCartierEquation, actualResidueCartierNativeBasis,
    Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.trans_apply,
    actualResidueCartierGenerator]
  rfl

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

local instance : IsClosedImmersion C.embedding := C.closed
def actualResidueAmbientEquation (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k) :
    Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1) :=
  (C.embedding.app_surjective V.1 V.2
    (actualResidueCartierEquation C E k _ hV)).choose

theorem actualResidueAmbientEquation_lifts (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k) :
    C.embedding.app V.1 (actualResidueAmbientEquation C E k V hV) =
      actualResidueCartierEquation C E k _ hV :=
  (C.embedding.app_surjective V.1 V.2 _).choose_spec

theorem actualResidueJacobian_lift_independent (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    (h h' : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1))
    (hh : C.embedding.app V.1 h = C.embedding.app V.1 h') :
    C.embedding.app V.1 (ambientJacobian C k.1 k.2.1 hj ha h) =
      C.embedding.app V.1 (ambientJacobian C k.1 k.2.1 hj ha h') := by
  have hz : C.embedding.app V.1 (h-h') = 0 := by rw [map_sub, hh, sub_self]
  have hd := ambientJacobian_mem_ker C k.1 k.2.1 V.2 hj ha hz
  simpa only [map_sub, sub_eq_zero] using hd


end ArithCoh.Faltings.RiemannRochConstruction
