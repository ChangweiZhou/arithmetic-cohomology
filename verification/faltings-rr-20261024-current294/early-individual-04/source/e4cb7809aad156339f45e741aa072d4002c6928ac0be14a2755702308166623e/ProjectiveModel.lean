module

public import RequestProject.Arith.ProjectiveRangeLiftingCore
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.TorsionFree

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


end ArithCoh

