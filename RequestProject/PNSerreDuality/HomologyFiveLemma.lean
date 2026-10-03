module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Two out of three for the middle term of a morphism of short exact sequences

Mathlib's `HomologicalComplex.HomologySequence.quasiIso_τ₃` treats the third term. Here is the
middle term, from the four lemmas applied to the homology long exact sequences, for cochain
complexes indexed by `ℤ`.
-/

@[expose] public section

open CategoryTheory ComposableArrows Abelian

namespace ArithCoh.PNSerre

open HomologicalComplex HomologicalComplex.HomologySequence

variable {C : Type*} [Category* C] [Abelian C]
  {S₁ S₂ : ShortComplex (CochainComplex C ℤ)} (φ : S₁ ⟶ S₂)
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

include hS₁ hS₂

lemma mono_homologyMap_τ₂ (i : ℤ)
    (h₀ : Epi (homologyMap φ.τ₃ (i - 1))) (h₁ : Mono (homologyMap φ.τ₁ i))
    (h₃ : Mono (homologyMap φ.τ₃ i)) : Mono (homologyMap φ.τ₂ i) := by
  have hij : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
  exact mono_of_epi_of_mono_of_mono
    ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ (i - 1) i hij))
    (composableArrows₅_exact hS₁ (i - 1) i hij).δ₀.δ₀
    (composableArrows₅_exact hS₂ (i - 1) i hij).δ₀.δ₀ h₀ h₁ h₃

lemma epi_homologyMap_τ₂ (i : ℤ)
    (h₀ : Epi (homologyMap φ.τ₁ i)) (h₂ : Epi (homologyMap φ.τ₃ i))
    (h₃ : Mono (homologyMap φ.τ₁ (i + 1))) : Epi (homologyMap φ.τ₂ i) := by
  have hij : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  exact epi_of_epi_of_epi_of_mono
    ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ i (i + 1) hij))
    (composableArrows₅_exact hS₁ i (i + 1) hij).δlast.δlast
    (composableArrows₅_exact hS₂ i (i + 1) hij).δlast.δlast h₀ h₂ h₃

/-- **Two out of three for the middle term.** -/
lemma quasiIso_τ₂ (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  have e₁ : ∀ n, IsIso (homologyMap φ.τ₁ n) := fun n =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 (h₁.quasiIsoAt n)
  have e₃ : ∀ n, IsIso (homologyMap φ.τ₃ n) := fun n =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 (h₃.quasiIsoAt n)
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := mono_homologyMap_τ₂ φ hS₁ hS₂ i inferInstance inferInstance inferInstance
  have := epi_homologyMap_τ₂ φ hS₁ hS₂ i inferInstance inferInstance inferInstance
  exact isIso_of_mono_of_epi _

omit hS₁ hS₂ in
/-- The same, with the short exact sequences given first. -/
lemma quasiIso_τ₂_of (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)
    (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ :=
  quasiIso_τ₂ φ hS₁ hS₂ h₁ h₃

end ArithCoh.PNSerre
