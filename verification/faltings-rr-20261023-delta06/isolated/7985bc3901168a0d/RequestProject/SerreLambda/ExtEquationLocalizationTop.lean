module

public import RequestProject.SerreLambda.ExtEquationLocalizationRows
public import RequestProject.SerreLambda.RegularSequenceTopExt
public import Mathlib.RingTheory.Regular.Flat

/-! The normalized actual top functional commutes with scalar extension.
This identifies the coefficient map needed after transporting the retained
Yoneda extension through the exact scalar-extension functor. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TensorProduct

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {B S : Type u} [CommRing B] [CommRing S]

/-- The coordinate regularity used by the retained resolution is exactly
Mathlib's weak regularity, so flat coefficient change supplies the new proof. -/
theorem equationFamily_isWeaklyRegular : ∀ {n : ℕ} (f : Fin n → B),
    RegularEquationFamily n f → RingTheory.Sequence.IsWeaklyRegular B (List.ofFn f) := by
  intro n
  induction n with
  | zero => intro f hf; simp
  | succ n ih =>
      intro f hf
      rw [List.ofFn_succ', List.concat_eq_append,
        RingTheory.Sequence.isWeaklyRegular_append_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      refine ⟨ih _ hf.1, ?_⟩
      rw [ideal_smul_top_self, ofList_ofFn_ideal]
      exact (quotient_regular_iff _ _).2 hf.2

/-- In particular, a localization needs no separately supplied regularity
hypothesis for the image equation family. -/
theorem equationFamily_regular_of_flat (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (hf : RegularEquationFamily n f) :
    RegularEquationFamily n (ρ ∘ f) := by
  letI := ρ.toAlgebra
  letI : Module.Flat B S := hρ
  apply regularEquationFamily_of_isWeaklyRegular
  simpa only [List.map_ofFn] using (equationFamily_isWeaklyRegular f hf).of_flat (S := S)

/-- The top coordinate, in the retained recursive order, commutes with
coefficient change in every codimension, including zero. -/
theorem equationTermCoeffMap_top_coordinate (ρ : B →+* S) :
    ∀ n (x : EquationTerm B n n),
      equationTopEquiv S n (equationTermCoeffMap ρ n n x) =
        ρ (equationTopEquiv B n x)
  | 0, _ => rfl
  | n + 1, x => equationTermCoeffMap_top_coordinate ρ n x.2

/-- The normalized top cochain is the actual top-coordinate functional. -/
theorem equationTopHomEquiv_symm_one (n : ℕ) :
    (equationTopHomEquiv B n).symm 1 = (equationTopEquiv B n).toLinearMap := by
  apply (equationTopHomEquiv B n).injective
  simp

/-- Literal coefficient-functor square for the normalized top functional. -/
theorem equationTopCoordinate_extendScalars (ρ : B →+* S) (n : ℕ) :
    (ModuleCat.extendScalars ρ).map
        (ModuleCat.ofHom (equationTopEquiv B n).toLinearMap) ≫
      (equationTermExtendScalarsIso ρ 0 0).hom =
    (equationTermExtendScalarsIso ρ n n).hom ≫
      ModuleCat.ofHom (equationTopEquiv S n).toLinearMap := by
  letI := ρ.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change equationTermBaseChange B S 0 0
      ((1 : S) ⊗ₜ[B] equationTopEquiv B n x) =
    equationTopEquiv S n (equationTermBaseChange B S n n ((1 : S) ⊗ₜ[B] x))
  rw [equationTermBaseChange_tmul, equationTermBaseChange_tmul, one_smul, one_smul]
  exact (equationTermCoeffMap_top_coordinate ρ n x).symm

/-- Composing with the genuine top projection gives the actual top cochain. -/
theorem equationTopProjection_functional {k : ℕ} (f : Fin (k + 1) → B)
    (hf : RegularEquationFamily (k + 1) f) :
    equationResolutionProjection f (k + 1) ≫
        equationTopSyzygyHomEquiv f hf ((equationTopHomEquiv B (k + 1)).symm 1) =
      ModuleCat.ofHom (equationTopEquiv B (k + 1)).toLinearMap := by
  rw [equationTopHomEquiv_symm_one]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change equationTopEquiv B (k + 1)
    ((equationTopImageEquiv f hf).symm (equationTopImageEquiv f hf x)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The actual terminal syzygy functional is compatible with flat coefficient
change. The two regularity hypotheses certify the original retained rows. -/
theorem equationTopSyzygyFunctional_extendScalars (ρ : B →+* S) (hρ : ρ.Flat)
    {k : ℕ} (f : Fin (k + 1) → B)
    (hf : RegularEquationFamily (k + 1) f)
    (hg : RegularEquationFamily (k + 1) (ρ ∘ f)) :
    (ModuleCat.extendScalars ρ).map
        (equationTopSyzygyHomEquiv f hf ((equationTopHomEquiv B (k + 1)).symm 1)) ≫
      (equationTermExtendScalarsIso ρ 0 0).hom =
    (equationSyzygyExtendScalarsIso ρ hρ f (k + 1)).hom ≫
      equationTopSyzygyHomEquiv (ρ ∘ f) hg ((equationTopHomEquiv S (k + 1)).symm 1) := by
  letI : Epi (equationResolutionProjection f (k + 1)) :=
    (ModuleCat.epi_iff_surjective _).2 (equationDifferential f k).surjective_rangeRestrict
  apply (cancel_epi ((ModuleCat.extendScalars ρ).map
    (equationResolutionProjection f (k + 1)))).1
  rw [← Functor.map_comp_assoc, equationTopProjection_functional,
    equationTopCoordinate_extendScalars, ← Category.assoc,
    equationSyzygyExtendScalarsIso_projection, Category.assoc,
    equationTopProjection_functional]

end ArithCoh.SerreLambda
