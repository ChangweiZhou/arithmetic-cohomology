module

public import RequestProject.Arith.TwoTermQuasiIsoCore
public import Mathlib.Algebra.Module.Projective

/-! Original finite-projective model construction on the unchanged supported S6 differential.
Verification status is recorded by source-bound receipts under verification/.
Normalized determinant comparison and signed coherence remain separate. -/

@[expose] public section
noncomputable section
namespace ArithCoh
variable {R : Type*} [CommRing R]

lemma mem_range_of_mk_eq_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M]
    [Module R N] {f : M →ₗ[R] N} {y : N}
    (h : (Submodule.Quotient.mk y : N ⧸ LinearMap.range f) = 0) : y ∈ LinearMap.range f :=
  (Submodule.Quotient.mk_eq_zero _).1 h

/-- Lifting a map with values in `range f` along `f`, from a projective module. -/
lemma exists_lift_range {M N S : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup S]
    [Module R M] [Module R N] [Module R S] [Module.Projective R S] (f : M →ₗ[R] N)
    (g : S →ₗ[R] N) (hg : ∀ s, g s ∈ LinearMap.range f) : ∃ h : S →ₗ[R] M, f ∘ₗ h = g := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f.rangeRestrict
    (g.codRestrict _ hg) f.surjective_rangeRestrict
  refine ⟨h, LinearMap.ext fun s => ?_⟩
  have := congrArg (fun k => (k s : N)) hh
  simpa using this

end ArithCoh
