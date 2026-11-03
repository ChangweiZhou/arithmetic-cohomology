import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Length

/-!
# Nakayama for the Petri map

The local Petri index `Ind_v` is the length of the cokernel of the
multiplication map `Sym² H⁰(ω) → H⁰(ω²)` over the local ring at `v`.  If the
map is surjective modulo the maximal ideal (that is, on the special fibre),
then it is surjective and `Ind_v = 0`.  Nodes therefore contribute to `Ind`
only where the special-fibre Petri map actually fails.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.LooseEnds

variable {R M N : Type*} [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]

/-- Surjectivity modulo `𝔪` implies surjectivity. -/
theorem range_eq_top_of_sup_maximal (f : M →ₗ[R] N)
    (h : LinearMap.range f ⊔ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) = ⊤) :
    LinearMap.range f = ⊤ := by
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot
    (Module.Finite.fg_top) (IsLocalRing.maximalIdeal_le_jacobson _) ?_)
  rw [h]

/-- Reduction-mod-`𝔪` form: if the composite to `N/𝔪N` is surjective then `f` is. -/
theorem surjective_of_surjective_mod_maximal (f : M →ₗ[R] N)
    (h : Function.Surjective
      ((IsLocalRing.maximalIdeal R • (⊤ : Submodule R N)).mkQ ∘ₗ f)) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  apply range_eq_top_of_sup_maximal
  refine eq_top_iff.mpr fun n _ => ?_
  obtain ⟨m, hm⟩ := h ((IsLocalRing.maximalIdeal R • (⊤ : Submodule R N)).mkQ n)
  have hd : f m - n ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) := by
    rw [← Submodule.Quotient.eq]; simpa using hm
  have : n = f m - (f m - n) := by abel
  rw [this]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨m, rfl⟩) (Submodule.mem_sup_right hd)

/-- Hence the cokernel length (the local Petri index) vanishes. -/
theorem cokernel_length_zero_of_surjective_mod_maximal (f : M →ₗ[R] N)
    (h : Function.Surjective
      ((IsLocalRing.maximalIdeal R • (⊤ : Submodule R N)).mkQ ∘ₗ f)) :
    Module.length R (N ⧸ LinearMap.range f) = 0 := by
  rw [LinearMap.range_eq_top.mpr (surjective_of_surjective_mod_maximal f h)]
  exact Module.length_eq_zero

end ArithCoh.Parshin.LooseEnds
