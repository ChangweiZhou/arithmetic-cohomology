module

public import RequestProject.SerreLambda.FramedEquationExtCoordinates

/-! The scalar of an actual morphism between locally free rank-one source
modules acts on the original signed top-Ext coordinates. The scalar square
is derived from the morphism and frames, not supplied as a premise. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda
open ExtEquationChange ArithCoh.RelativeCanonical

variable {B : Type} [CommRing B] (I : Ideal B)

/-- Every ambient-linear endomorphism of the quotient is multiplication by
its actual value on one. -/
theorem quotientEndomorphism_eq_scalar
    (s : ModuleCat.of B (B ⧸ I) ⟶ ModuleCat.of B (B ⧸ I)) :
    s = quotientScalarHom I (s 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := s.hom.map_smul r (1 : B ⧸ I)
  change s (Ideal.Quotient.mk I r * 1) = Ideal.Quotient.mk I r * s 1 at h
  change s (Ideal.Quotient.mk I r) = s 1 * Ideal.Quotient.mk I r
  rw [mul_one] at h
  exact h.trans (mul_comm _ _)

variable {M M' W : ModuleCat B}

/-- The scalar of the original source morphism in the two specified frames. -/
def framedSourceScalar (eM : M ≅ ModuleCat.of B (B ⧸ I))
    (eM' : M' ≅ ModuleCat.of B (B ⧸ I)) (s : M' ⟶ M) : B ⧸ I :=
  (eM'.inv ≫ s ≫ eM.hom) 1

/-- The actual coordinate square for a source morphism. -/
theorem framedSourceScalar_square (eM : M ≅ ModuleCat.of B (B ⧸ I))
    (eM' : M' ≅ ModuleCat.of B (B ⧸ I)) (s : M' ⟶ M) :
    s ≫ eM.hom = eM'.hom ≫ quotientScalarHom I (framedSourceScalar I eM eM' s) := by
  unfold framedSourceScalar
  rw [← quotientEndomorphism_eq_scalar I (eM'.inv ≫ s ≫ eM.hom)]
  simp only [Iso.hom_inv_id_assoc]

/-- Pullback of actual Ext classes multiplies their framed coordinates by
the actual source scalar. Coefficient coordinates are unchanged. -/
theorem framedExtEquiv_precomp (eM : M ≅ ModuleCat.of B (B ⧸ I))
    (eM' : M' ≅ ModuleCat.of B (B ⧸ I)) (eW : W ≅ ModuleCat.of B B)
    (s : M' ⟶ M) (q : ℕ) (x : Ext M W q) :
    letI := quotientExtModule I (ModuleCat.of B B) q
    framedExtEquiv I eM' eW q ((Ext.mk₀ s).comp x (zero_add q)) =
      framedSourceScalar I eM eM' s • framedExtEquiv I eM eW q x := by
  letI := quotientExtModule I (ModuleCat.of B B) q
  have h := framedExtEquiv_naturality I eM eM' eW eW s (𝟙 W)
    (quotientScalarHom I (framedSourceScalar I eM eM' s))
    (𝟙 (ModuleCat.of B B)) (framedSourceScalar_square I eM eM' s)
    (by simp) q x
  simpa only [Ext.comp_mk₀_id, quotientExt_precomp_quotientScalarHom] using h

/-- The equation-normalized signed top-Ext coordinate has precisely the
same actual source-morphism scalar. The exterior reversal sign is retained. -/
theorem framedEquationExtCoordinate_precomp {n : ℕ}
    (f : Fin n → B) (hf : RegularEquationFamily n f) (hfI : familyIdeal f = I)
    (eM : M ≅ ModuleCat.of B (B ⧸ I))
    (eM' : M' ≅ ModuleCat.of B (B ⧸ I)) (eW : W ≅ ModuleCat.of B B)
    (s : M' ⟶ M) (x : Ext M W n) :
    framedEquationExtCoordinate f hf I hfI eM' eW
        ((Ext.mk₀ s).comp x (zero_add n)) =
      framedSourceScalar I eM eM' s *
        framedEquationExtCoordinate f hf I hfI eM eW x := by
  letI := quotientExtModule I (ModuleCat.of B B) n
  unfold framedEquationExtCoordinate
  rw [framedExtEquiv_precomp, map_smul, smul_eq_mul]

end ArithCoh.SerreLambda
