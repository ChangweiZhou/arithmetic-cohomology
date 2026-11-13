module

public import RequestProject.BaseLinear.ProjectiveModel
public import RequestProject.Curves.PerfectModel

/-! Exact original B8 comparison section omitted by the accepted ProjectiveModel
prefix. Declaration bodies below are copied byte-for-byte from the original
owner; the accepted finite-model prefix and range-lifting Core remain sole owners. -/

@[expose] public section
noncomputable section
universe u
open TensorProduct
namespace ArithCoh

variable {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [AddCommGroup C1]
  [Module R C0] [Module R C1]

/-! ### (B8) Model comparison over `R` -/

namespace FiniteProjectiveModel

variable {δ : C0 →ₗ[R] C1} (M M' M'' : FiniteProjectiveModel R δ)

lemma exists_comparison : ∃ u : TwoTermHom M.d M'.d, Nonempty (TwoTermHomotopy (M'.toC.comp u) M.toC) :=
  exists_lift_of_quasiIso M.toC M'.toC M'.quasiIso

end FiniteProjectiveModel

variable {δ : C0 →ₗ[R] C1}

/-- **(B8) The comparison chain map** between two finite projective models of the same complex:
an `R`-linear chain map `u : M → M'` with `toC' ∘ u ≃ toC` (`R`-linear chain homotopy). -/
def projectiveModel_comparison (M M' : FiniteProjectiveModel R δ) : TwoTermHom M.d M'.d :=
  (FiniteProjectiveModel.exists_comparison M M').choose

/-- The comparison lies over `C` up to `R`-linear homotopy. -/
theorem projectiveModel_comparison_spec (M M' : FiniteProjectiveModel R δ) :
    Nonempty (TwoTermHomotopy (M'.toC.comp (projectiveModel_comparison M M')) M.toC) :=
  (FiniteProjectiveModel.exists_comparison M M').choose_spec

/-- **(B8)** The comparison is a quasi-isomorphism. -/
theorem projectiveModel_comparison_isQuasiIso (M M' : FiniteProjectiveModel R δ) :
    IsQuasiIso (projectiveModel_comparison M M') :=
  isQuasiIso_of_comp_homotopy M.quasiIso M'.quasiIso _ (projectiveModel_comparison_spec M M').some

/-- **(B8) Uniqueness up to `R`-linear chain homotopy.** Any `R`-linear chain map over `C` is
homotopic to the comparison. -/
theorem projectiveModel_comparison_unique (M M' : FiniteProjectiveModel R δ)
    (u : TwoTermHom M.d M'.d) (H : TwoTermHomotopy (M'.toC.comp u) M.toC) :
    Nonempty (TwoTermHomotopy u (projectiveModel_comparison M M')) :=
  homotopy_of_comp_homotopy M'.quasiIso u (projectiveModel_comparison M M')
    (H.trans (projectiveModel_comparison_spec M M').some.symm)

/-- **(B8) Coherence: identity.** The self-comparison of a model is homotopic to the identity. -/
theorem projectiveModel_cmp_refl (M : FiniteProjectiveModel R δ) :
    Nonempty (TwoTermHomotopy (TwoTermHom.id M.d) (projectiveModel_comparison M M)) :=
  projectiveModel_comparison_unique M M _ (TwoTermHomotopy.refl _)

/-- **(B8) Coherence: composition.** `cmp(M', M'') ∘ cmp(M, M') ≃ cmp(M, M'')`. -/
theorem projectiveModel_cmp_trans (M M' M'' : FiniteProjectiveModel R δ) :
    Nonempty (TwoTermHomotopy
      ((projectiveModel_comparison M' M'').comp (projectiveModel_comparison M M'))
      (projectiveModel_comparison M M'')) := by
  refine projectiveModel_comparison_unique M M'' _ ?_
  exact ((projectiveModel_comparison_spec M' M'').some.compRight).trans
    (projectiveModel_comparison_spec M M').some

end ArithCoh
