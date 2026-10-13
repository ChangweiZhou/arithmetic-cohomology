module

public import RequestProject.BaseLinear.FiniteProjectiveModelExistenceCore
public import RequestProject.BaseLinear.FiniteProjectiveModelComparisonCore

public import RequestProject.BaseLinear.FiniteProjectiveModelCore

public import RequestProject.Curves.FiniteFreeModel

/-!
# Round 4D (IV–V): finite projective two-term models over a Dedekind domain

Let `R` be a commutative ring and `δ : C⁰ →ₗ[R] C¹` an `R`-linear two-term complex (below: the
`R`-linear actual Čech complex of a line bundle, with huge terms).

* `FiniteProjectiveModel R δ`: a two-term complex `d : P⁰ →ₗ[R] P¹` of **finite projective**
  `R`-modules with an `R`-linear quasi-isomorphism `P → C`.  Nothing is assumed free and nothing
  is assumed about `H¹` beyond what the quasi-isomorphism gives: `coker d ≃ H¹(C)`, torsion
  included (`FiniteProjectiveModel.H1_equiv`).
* **(B7)** `exists_finiteProjectiveModel`: over a **Dedekind domain** `R`, if `H⁰(C) = ker δ` is
  finite and torsion-free and `H¹(C) = coker δ` is finite, a model exists.  Construction (no
  basis of a projective module is chosen):
  1. `ker δ` is finite torsion-free, hence flat and finitely presented, hence projective;
  2. choose a surjection `π : R^m ↠ H¹(C)`; `K = ker π` is finite torsion-free, hence projective;
  3. `P⁰ = ker δ × K`, `P¹ = R^m`, `d(h, k) = k`; the chain map sends `(h, k) ↦ h + σ(k)` and is a
     lift of `π` in degree one (projective lifting).
  The quasi-isomorphism is proved on kernels and cokernels (no rank argument).
* **(B8)** model comparison over `R`: `projectiveModel_comparison` (a chain map over `C`),
  `projectiveModel_comparison_isQuasiIso`, `projectiveModel_comparison_unique` (unique up to
  `R`-linear chain homotopy), `projectiveModel_cmp_refl`, `projectiveModel_cmp_trans` (coherence,
  up to homotopy, and on compact-cone cohomology).
-/

@[expose] public section

noncomputable section

universe u

open TensorProduct

namespace ArithCoh

variable {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [AddCommGroup C1]
  [Module R C0] [Module R C1]


/-- A two-term complex with **zero differential** and projective degree-one term whose terms are
identified `R`-linearly with `H⁰` and `H¹` of `δ` admits an `R`-linear quasi-isomorphism to `δ`
(the `R`-linear version of the Round-4C lemma `exists_quasiIso_of_zero_differential`). -/
theorem exists_quasiIso_of_zero_differentialR {δ : C0 →ₗ[R] C1} {P0 P1 : Type*} [AddCommGroup P0]
    [AddCommGroup P1] [Module R P0] [Module R P1] [Module.Projective R P1] (d : P0 →ₗ[R] P1)
    (hd : d = 0) (e0 : P0 ≃ₗ[R] TwoTermH0 δ) (e1 : P1 ≃ₗ[R] TwoTermH1 δ) :
    ∃ f : TwoTermHom d δ, IsQuasiIso f := by
  subst hd
  obtain ⟨f1, hf1⟩ := Module.projective_lifting_property (LinearMap.range δ).mkQ e1.toLinearMap
    (Submodule.mkQ_surjective _)
  have hf1' : ∀ x, (Submodule.Quotient.mk (f1 x) : C1 ⧸ LinearMap.range δ) = e1 x :=
    fun x => congrArg (fun k => k x) hf1
  refine ⟨{ f0 := (LinearMap.ker δ).subtype ∘ₗ e0.toLinearMap, f1 := f1, comm := ?_ }, ⟨?_, ?_⟩⟩
  · ext x; simp
  · constructor
    · intro x y hxy
      have : e0 x.1 = e0 y.1 := Subtype.ext (congrArg Subtype.val hxy)
      exact Subtype.ext (e0.injective this)
    · intro y
      exact ⟨⟨e0.symm y, by simp⟩, Subtype.ext (by simp)⟩
  · constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Submodule.Quotient.induction_on with | _ x =>
      rw [TwoTermHom.H1map_mk] at hx
      change Submodule.Quotient.mk (f1 x) = 0 at hx
      rw [hf1', LinearEquiv.map_eq_zero_iff] at hx
      rw [hx, Submodule.Quotient.mk_zero]
    · intro y
      refine ⟨Submodule.Quotient.mk (e1.symm y), ?_⟩
      rw [TwoTermHom.H1map_mk]
      change Submodule.Quotient.mk (f1 _) = y
      rw [hf1', LinearEquiv.apply_symm_apply]

variable {δ : C0 →ₗ[R] C1}

/-! ### Compact cohomology of finite projective models and its independence -/

namespace FiniteProjectiveModel

variable (M M' M'' : FiniteProjectiveModel R δ)

/-- `H⁰_cmp(M) ≃ H⁰_cmp(M')`, induced by the comparison quasi-isomorphism. -/
def cmpEquiv0 : H0cmp (M.d.restrictScalars ℤ) ≃ₗ[ℤ] H0cmp (M'.d.restrictScalars ℤ) :=
  compactConeEquiv0 (projectiveModel_comparison M M') (projectiveModel_comparison_isQuasiIso M M')

/-- `H¹_cmp(M) ≃ H¹_cmp(M')`, induced by the comparison quasi-isomorphism. -/
def cmpEquiv1 : H1cmp (M.d.restrictScalars ℤ) ≃ₗ[ℤ] H1cmp (M'.d.restrictScalars ℤ) :=
  compactConeEquiv1 (projectiveModel_comparison M M') (projectiveModel_comparison_isQuasiIso M M')

/-- `H²_cmp(M) ≃ H²_cmp(M')`, induced by the comparison quasi-isomorphism. -/
def cmpEquiv2 : H2cmp (M.d.restrictScalars ℤ) ≃ₗ[ℤ] H2cmp (M'.d.restrictScalars ℤ) :=
  compactConeEquiv2 (projectiveModel_comparison M M') (projectiveModel_comparison_isQuasiIso M M')

/-- Every chain map over `C` induces the canonical maps on compact cohomology. -/
theorem cmp_eq_of_over (u : TwoTermHom M.d M'.d) (H : TwoTermHomotopy (M'.toC.comp u) M.toC) :
    u.cmp0 = (cmpEquiv0 M M').toLinearMap ∧ u.cmp1 = (cmpEquiv1 M M').toLinearMap ∧
      u.cmp2 = (cmpEquiv2 M M').toLinearMap := by
  obtain ⟨H'⟩ := projectiveModel_comparison_unique M M' u H
  exact ⟨TwoTermHom.cmp0_eq_of_homotopy H', TwoTermHom.cmp1_eq_of_homotopy H',
    TwoTermHom.cmp2_eq_of_homotopy H'⟩

/-- Coherence on compact cohomology: identity. -/
theorem cmpEquiv_refl :
    (cmpEquiv0 M M).toLinearMap = LinearMap.id ∧ (cmpEquiv1 M M).toLinearMap = LinearMap.id ∧
      (cmpEquiv2 M M).toLinearMap = LinearMap.id := by
  obtain ⟨h0, h1, h2⟩ := cmp_eq_of_over M M (TwoTermHom.id M.d) (TwoTermHomotopy.refl _)
  exact ⟨h0 ▸ TwoTermHom.cmp0_id _, h1 ▸ TwoTermHom.cmp1_id _, h2 ▸ TwoTermHom.cmp2_id _⟩

/-- Coherence on compact cohomology: composition. -/
theorem cmpEquiv_trans :
    (cmpEquiv0 M' M'').toLinearMap ∘ₗ (cmpEquiv0 M M').toLinearMap =
        (cmpEquiv0 M M'').toLinearMap ∧
      (cmpEquiv1 M' M'').toLinearMap ∘ₗ (cmpEquiv1 M M').toLinearMap =
        (cmpEquiv1 M M'').toLinearMap ∧
      (cmpEquiv2 M' M'').toLinearMap ∘ₗ (cmpEquiv2 M M').toLinearMap =
        (cmpEquiv2 M M'').toLinearMap := by
  have H : TwoTermHomotopy (M''.toC.comp ((projectiveModel_comparison M' M'').comp
      (projectiveModel_comparison M M'))) M.toC := by
    exact ((projectiveModel_comparison_spec M' M'').some.compRight).trans
      (projectiveModel_comparison_spec M M').some
  obtain ⟨h0, h1, h2⟩ := cmp_eq_of_over M M'' _ H
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0, TwoTermHom.cmp0_comp]; rfl
  · rw [← h1, TwoTermHom.cmp1_comp]; rfl
  · rw [← h2, TwoTermHom.cmp2_comp]; rfl

end FiniteProjectiveModel

end ArithCoh

