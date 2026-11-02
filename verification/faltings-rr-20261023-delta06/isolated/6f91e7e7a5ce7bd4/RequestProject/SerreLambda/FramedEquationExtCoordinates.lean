module

public import RequestProject.SerreLambda.ExtFramedCoefficients
public import RequestProject.SerreLambda.ExtAtlasExtCoordinates
public import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition

/-! Actual equation-normalized Ext coordinates in genuine source and coefficient
frames. The equation determinant, inverse source factor and direct coefficient
factor are derived from the previously checked actual maps. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Abelian
namespace ArithCoh.SerreLambda
open ExtEquationChange ArithCoh.RelativeCanonical

variable {B : Type} [CommRing B] {n : ℕ} {M W : ModuleCat B}

/-- The original signed Ext/conormal coordinate after actual source and
coefficient transport. -/
def framedEquationExtCoordinate (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (hfI : familyIdeal f = I)
    (eM : M ≅ ModuleCat.of B (B ⧸ I)) (eW : W ≅ ModuleCat.of B B)
    (x : Ext M W n) : B ⧸ I :=
  (equationExtModuleFrameAtIdeal f hf I hfI).hom (framedExtEquiv I eM eW n x)

/-- The actual signed module frame has the same equation determinant law.
Its common reversal sign is retained in both coordinates. -/
theorem equationExtModuleFrameAtIdeal_matrix (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ b, g b = ∑ d, a b d * f d)
    (x : Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n) :
    (equationExtModuleFrameAtIdeal g hg I hgI).hom x =
      Ideal.Quotient.mk I a.det * (equationExtModuleFrameAtIdeal f hf I hfI).hom x := by
  rw [equationExtModuleFrameAtIdeal_apply, equationExtModuleFrameAtIdeal_apply,
    equationExtQuotientAtIdeal_matrix f g hf hg I hfI hgI a ha]
  ring

/-- The three actual changes contribute respectively the equation determinant,
inverse source coordinate and direct coefficient coordinate. -/
theorem framedEquationExtCoordinate_change (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ b, g b = ∑ d, a b d * f d)
    (eM eM' : M ≅ ModuleCat.of B (B ⧸ I))
    (eW eW' : W ≅ ModuleCat.of B B) (u : (B ⧸ I)ˣ) (v : B)
    (hM : eM'.hom = eM.hom ≫ quotientScalarHom I (u : B ⧸ I))
    (hW : eW'.hom = eW.hom ≫ (v • 𝟙 (ModuleCat.of B B)))
    (x : Ext M W n) :
    framedEquationExtCoordinate g hg I hgI eM' eW' x =
      (Ideal.Quotient.mk I a.det * Ideal.Quotient.mk I v *
        ((u⁻¹ : (B ⧸ I)ˣ) : B ⧸ I)) *
      framedEquationExtCoordinate f hf I hfI eM eW x := by
  letI := quotientExtModule I (ModuleCat.of B B) n
  have h := framedExtEquiv_frame_change I eM eM' eW eW' u v hM hW n x
  unfold framedEquationExtCoordinate
  rw [h, map_smul, smul_eq_mul,
    equationExtModuleFrameAtIdeal_matrix f g hf hg I hfI hgI a ha]
  ring

end ArithCoh.SerreLambda
