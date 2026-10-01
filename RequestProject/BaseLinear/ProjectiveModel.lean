module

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

variable (R) in
/-- A **finite projective model** of the `R`-linear two-term complex `δ : C⁰ → C¹`: a two-term
complex `d : P⁰ → P¹` of finitely generated projective `R`-modules with an `R`-linear
quasi-isomorphism `P → C`. -/
structure FiniteProjectiveModel (δ : C0 →ₗ[R] C1) where
  /-- Degree-zero term. -/
  P0 : Type u
  /-- Degree-one term. -/
  P1 : Type u
  [acg0 : AddCommGroup P0]
  [acg1 : AddCommGroup P1]
  [mod0 : Module R P0]
  [mod1 : Module R P1]
  [proj0 : Module.Projective R P0]
  [fin0 : Module.Finite R P0]
  [proj1 : Module.Projective R P1]
  [fin1 : Module.Finite R P1]
  /-- The differential. -/
  d : P0 →ₗ[R] P1
  /-- The comparison chain map to `C`. -/
  toC : TwoTermHom d δ
  /-- The comparison is a quasi-isomorphism. -/
  quasiIso : IsQuasiIso toC

attribute [instance] FiniteProjectiveModel.acg0 FiniteProjectiveModel.acg1
  FiniteProjectiveModel.mod0 FiniteProjectiveModel.mod1 FiniteProjectiveModel.proj0
  FiniteProjectiveModel.fin0 FiniteProjectiveModel.proj1 FiniteProjectiveModel.fin1

namespace FiniteProjectiveModel

variable {δ : C0 →ₗ[R] C1} (M : FiniteProjectiveModel R δ)

/-- `ker(P⁰ → P¹) ≃ₗ[R] H⁰(C)`. -/
def H0_equiv : TwoTermH0 M.d ≃ₗ[R] TwoTermH0 δ := LinearEquiv.ofBijective M.toC.H0map M.quasiIso.1

/-- `coker(P⁰ → P¹) ≃ₗ[R] H¹(C)`, torsion included. -/
def H1_equiv : TwoTermH1 M.d ≃ₗ[R] TwoTermH1 δ := LinearEquiv.ofBijective M.toC.H1map M.quasiIso.2

end FiniteProjectiveModel

/-! ### (B7) Existence over a Dedekind domain -/

/-- A finite torsion-free module over a Dedekind domain is projective. -/
theorem projective_of_finite_torsionFree_dedekind [IsDedekindDomain R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    Module.Projective R M := by
  haveI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  exact Module.Flat.projective_of_finitePresentation

section Existence

variable [IsDedekindDomain R] {δ : C0 →ₗ[R] C1}

/-- **(B7) Existence of a finite projective model over a Dedekind domain.**  If `H⁰ = ker δ` is
finite and torsion-free and `H¹ = coker δ` is finite, then `δ` admits a finite projective model.
`H¹` is not assumed projective or torsion-free. -/
theorem exists_finiteProjectiveModel (h0fin : Module.Finite R (LinearMap.ker δ))
    (h0tf : Module.IsTorsionFree R (LinearMap.ker δ))
    (h1fin : Module.Finite R (C1 ⧸ LinearMap.range δ)) :
    Nonempty (FiniteProjectiveModel R δ) := by
  haveI := projective_of_finite_torsionFree_dedekind (R := R) (LinearMap.ker δ)
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R (C1 ⧸ LinearMap.range δ)
  obtain ⟨p1, hp1⟩ := Module.projective_lifting_property (LinearMap.range δ).mkQ π
    (Submodule.mkQ_surjective _)
  have hp1' : ∀ x, (Submodule.Quotient.mk (p1 x) : C1 ⧸ LinearMap.range δ) = π x :=
    fun x => congrArg (fun k => k x) hp1
  set K := LinearMap.ker π with hK
  haveI := projective_of_finite_torsionFree_dedekind (R := R) K
  obtain ⟨σ, hσ⟩ := exists_lift_range δ (p1 ∘ₗ K.subtype) (fun k => by
    apply mem_range_of_mk_eq_zero
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, hp1']
    exact k.2)
  have hσ' : ∀ k, δ (σ k) = p1 k := fun k => congrArg (fun f => f k) hσ
  let d : (LinearMap.ker δ × K) →ₗ[R] (Fin m → R) := K.subtype ∘ₗ LinearMap.snd R _ _
  let f0 : (LinearMap.ker δ × K) →ₗ[R] C0 :=
    (LinearMap.ker δ).subtype ∘ₗ LinearMap.fst R _ _ + σ ∘ₗ LinearMap.snd R _ _
  have hcomm : δ ∘ₗ f0 = p1 ∘ₗ d := by
    ext x
    · simp [f0, d]
    · simp [f0, d, hσ']
  let t : TwoTermHom d δ := { f0 := f0, f1 := p1, comm := hcomm }
  refine ⟨{ P0 := _, P1 := _, d := d, toC := t, quasiIso := ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ }⟩
  · rintro ⟨⟨a, k⟩, hak⟩ ⟨⟨a', k'⟩, hak'⟩ h
    have hk : k = 0 := Subtype.ext hak
    have hk' : k' = 0 := Subtype.ext hak'
    subst hk hk'
    have h' : (a : C0) = a' := by
      have := congrArg Subtype.val h
      simpa [t, f0] using this
    have : a = a' := Subtype.ext h'
    subst this; rfl
  · rintro ⟨y, hy⟩
    refine ⟨⟨(⟨y, hy⟩, 0), by simp [d]⟩, Subtype.ext ?_⟩
    simp [t, f0]
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ x =>
    rw [TwoTermHom.H1map_mk, Submodule.Quotient.mk_eq_zero] at hx
    have hπx : π x = 0 := by
      rw [← hp1']; exact (Submodule.Quotient.mk_eq_zero _).2 hx
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨(0, ⟨x, hπx⟩), by simp [d]⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with | _ y =>
    obtain ⟨x, hx⟩ := hπ (Submodule.Quotient.mk y)
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    rw [TwoTermHom.H1map_mk]
    change Submodule.Quotient.mk (p1 x) = _
    rw [hp1', hx]

end Existence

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
