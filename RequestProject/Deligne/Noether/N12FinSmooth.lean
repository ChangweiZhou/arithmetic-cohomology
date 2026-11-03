import Mathlib.RingTheory.Smooth.Basic

/-! # Finiteness of nodal places, local step 1: formal smoothness forbids `ϖ ∈ 𝔪²`

`n12_not_mem_sq_of_formallySmooth`: if `S` is formally smooth over `R₀` and there is an
`R₀`-algebra `C` with `ϖ² = 0 ≠ ϖ` in `C` and an `R₀`-map `S → C/(ϖ)` killing `I`, then
`ϖ ∉ I²`. (Lift to `ψ : S → C`; `ψ(I) ⊆ (ϖ)`, so `ψ(I²) ⊆ (ϖ²) = 0`, but `ψ(ϖ) = ϖ ≠ 0`.)
For `S = 𝒪_{X,x}` over `R₀ = 𝒪_{K,v}`, `I = 𝔪_x`, the test algebra is `C = (R₀/ϖ²)[T]/(f̃)`
with `f̃` a monic lift of the minimal polynomial of a generator of `κ(x)/κ(v)` (to be built).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Deligne.Noether

/-- **Lifting obstruction.** If `S` is formally smooth over `R₀` and some `R₀`-algebra `C` has
`ϖ² = 0 ≠ ϖ` and an `R₀`-map `S → C/(ϖ)` killing an ideal `I`, then `ϖ ∉ I²` in `S`. -/
theorem n12_not_mem_sq_of_formallySmooth {R₀ S C : Type*} [CommRing R₀] [CommRing S]
    [CommRing C] [Algebra R₀ S] [Algebra R₀ C] [Algebra.FormallySmooth R₀ S]
    (I : Ideal S) (ϖ : R₀) (hsq : algebraMap R₀ C ϖ ^ 2 = 0) (hne : algebraMap R₀ C ϖ ≠ 0)
    (g : S →ₐ[R₀] C ⧸ Ideal.span {algebraMap R₀ C ϖ}) (hg : ∀ a ∈ I, g a = 0) :
    algebraMap R₀ S ϖ ∉ I ^ 2 := by
  have hJ2 : Ideal.span {algebraMap R₀ C ϖ} ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, hsq, Ideal.span_singleton_eq_bot]
  have hnil : IsNilpotent (Ideal.span {algebraMap R₀ C ϖ}) := ⟨2, by rw [hJ2]; rfl⟩
  let ψ : S →ₐ[R₀] C := Algebra.FormallySmooth.lift _ hnil g
  have hmem : ∀ a ∈ I, ψ a ∈ Ideal.span {algebraMap R₀ C ϖ} := by
    intro a ha
    rw [← Ideal.Quotient.eq_zero_iff_mem, Algebra.FormallySmooth.mk_lift]
    exact hg a ha
  have hmap : Ideal.map (ψ : S →+* C) I ≤ Ideal.span {algebraMap R₀ C ϖ} := Ideal.map_le_iff_le_comap.mpr hmem
  intro h
  have h2 : (ψ : S →+* C) (algebraMap R₀ S ϖ) ∈ Ideal.span {algebraMap R₀ C ϖ} ^ 2 := by
    have := Ideal.mem_map_of_mem (ψ : S →+* C) h
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hmap 2 this
  rw [hJ2, Ideal.mem_bot] at h2
  apply hne
  rw [← h2]
  exact (ψ.commutes ϖ).symm

end ArithCoh.Deligne.Noether
