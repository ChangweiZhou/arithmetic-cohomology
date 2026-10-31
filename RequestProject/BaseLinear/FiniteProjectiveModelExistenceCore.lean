module

public import RequestProject.BaseLinear.FiniteProjectiveModelCore
public import RequestProject.Arith.ProjectiveTwoTermLiftingCore
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

@[expose] public section
noncomputable section

universe u

namespace ArithCoh

variable {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [AddCommGroup C1]
  [Module R C0] [Module R C1]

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
