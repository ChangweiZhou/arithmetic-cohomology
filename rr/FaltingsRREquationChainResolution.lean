import RequestProject.SerreLambda.RegularSequenceTopExt
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! SOURCE ONLY / UNCOMPILED. Bundle the EXISTING recursive equation terms,
differential, and quotient augmentation. No resolution is chosen, replaced,
or inferred from a projective-dimension bound. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical
universe u
variable {B : Type u} [CommRing B] {n : ℕ}

/-- The actual retained recursive equation differential as a chain complex. -/
def equationChainComplex (F : Fin n → B) : ChainComplex (ModuleCat B) ℕ :=
  ChainComplex.of (fun q => ModuleCat.of B (EquationTerm B n q))
    (fun q => ModuleCat.ofHom (equationDifferential F q)) (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact equationDifferential_squared F q x)

@[simp] theorem equationChainComplex_d (F : Fin n → B) (q : ℕ) :
    (equationChainComplex F).d (q+1) q = ModuleCat.ofHom (equationDifferential F q) :=
  ChainComplex.of_d _ _ _ q

private theorem equationChainAugmentation_condition (F : Fin n → B) :
    (equationChainComplex F).d 1 0 ≫ ModuleCat.ofHom (equationAugmentation F) = 0 := by
  rw [equationChainComplex_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (equationAugmentation_exact F _).mpr ⟨x,rfl⟩

/-- Literal original quotient augmentation. -/
def equationChainAugmentation (F : Fin n → B) :
    equationChainComplex F ⟶ (ChainComplex.single₀ (ModuleCat B)).obj (equationSyzygy F 0) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom (equationAugmentation F),equationChainAugmentation_condition F⟩

@[simp] theorem equationChainAugmentation_f_zero (F : Fin n → B) :
    (equationChainAugmentation F).f 0 = ModuleCat.ofHom (equationAugmentation F) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private theorem equationChainComplex_exactAt_succ (F : Fin n → B)
    (hF : RegularEquationFamily n F) (q : ℕ) :
    (equationChainComplex F).ExactAt (q+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (q+1+1) (q+1) q (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : equationDifferential F q x = 0 := by
    simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_g, equationChainComplex_d,
      ModuleCat.hom_ofHom] using hx
  obtain ⟨w, hw⟩ := equationDifferential_exact F hF q x hx'
  exact ⟨w, by
    simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_f, equationChainComplex_d,
      ModuleCat.hom_ofHom] using hw⟩

private theorem equationChainComplex_exact_augmentation (F : Fin n → B) :
    (ShortComplex.mk ((equationChainComplex F).d 1 0)
      (ModuleCat.ofHom (equationAugmentation F)) (equationChainAugmentation_condition F)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y, hy⟩ := (equationAugmentation_exact F x).mp hx
  exact ⟨y, by simpa only [equationChainComplex_d F 0, ModuleCat.hom_ofHom] using hy⟩

/-- This is the existing free equation complex with its actual augmentation.
All degrees, including the proved zero tail, are retained. -/
def equationChainProjectiveResolution (F : Fin n → B)
    (hF : RegularEquationFamily n F) : ProjectiveResolution (equationSyzygy F 0) where
  complex := equationChainComplex F
  projective q := by
    change Projective (ModuleCat.of B (EquationTerm B n q))
    infer_instance
  π := equationChainAugmentation F
  quasiIso := ⟨fun q => by
    cases q with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨equationChainComplex_exact_augmentation F, ?_⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [equationChainComplex]) (by simp [equationChainAugmentation])
        · exact (ModuleCat.epi_iff_surjective _).mpr (equationAugmentation_surjective F)
      all_goals rfl
    | succ q =>
      rw [quasiIsoAt_iff_exactAt']
      · exact equationChainComplex_exactAt_succ F hF q
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

@[simp] theorem equationChainProjectiveResolution_projection (F : Fin n → B)
    (hF : RegularEquationFamily n F) (q : ℕ) :
    (equationChainProjectiveResolution F hF).complex.d (q+1) q ≫
      equationResolutionProjection F q = 0 := by
  cases q with
  | zero => exact equationChainAugmentation_condition F
  | succ q =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simpa only [equationChainProjectiveResolution, equationChainComplex_d] using
      equationDifferential_squared F q x

/-- The top literal cochain is closed because the next actual equation term
is proved zero. There is no omitted terminal syzygy. -/
theorem equationChainProjectiveResolution_top_closed (F : Fin n → B)
    (hF : RegularEquationFamily n F) (φ : EquationHomTerm B n n) :
    (equationChainProjectiveResolution F hF).complex.d (n+1) n ≫ ModuleCat.ofHom φ = 0 := by
  haveI : Subsingleton ((equationChainProjectiveResolution F hF).complex.X (n+1)) :=
    equationTerm_subsingleton B n (n+1) (Nat.lt_succ_self n)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0]
  simp

end ArithCoh.SerreLambda
