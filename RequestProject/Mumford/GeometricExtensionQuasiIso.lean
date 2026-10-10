module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! The actual middle comparison in a geometric short exact sequence is a quasi-isomorphism. -/

@[expose] public section
open CategoryTheory CategoryTheory.ComposableArrows CategoryTheory.Abelian
open HomologicalComplex HomologicalComplex.HomologySequence

namespace ArithCoh.Mumford.GeometricExtensionQuasiIso

variable {R : Type} [CommRing R]
  {S₁ S₂ : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)}
  (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
  [QuasiIso φ.τ₁] [QuasiIso φ.τ₃]

include hS₁ hS₂ in
/-- Actual quasi-isomorphisms on the two ends suffice for the actual middle map. -/
theorem middle_quasiIso : QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : Mono (homologyMap φ.τ₂ n) := by
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ (n - 1) n
        (by change (n - 1) + 1 = n; omega)))
    · exact (composableArrows₅_exact hS₁ (n - 1) n
        (by change (n - 1) + 1 = n; omega)).δ₀.δ₀
    · exact (composableArrows₅_exact hS₂ (n - 1) n
        (by change (n - 1) + 1 = n; omega)).δ₀.δ₀
    · change Epi (homologyMap φ.τ₃ (n - 1)); infer_instance
    · change Mono (homologyMap φ.τ₁ n); infer_instance
    · change Mono (homologyMap φ.τ₃ n); infer_instance
  haveI : Epi (homologyMap φ.τ₂ n) := by
    apply epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ n (n + 1) rfl))
    · exact (composableArrows₅_exact hS₁ n (n + 1) rfl).δlast.δlast
    · exact (composableArrows₅_exact hS₂ n (n + 1) rfl).δlast.δlast
    · change Epi (homologyMap φ.τ₁ n); infer_instance
    · change Epi (homologyMap φ.τ₃ n); infer_instance
    · change Mono (homologyMap φ.τ₁ (n + 1)); infer_instance
  exact isIso_of_mono_of_epi _

end ArithCoh.Mumford.GeometricExtensionQuasiIso
