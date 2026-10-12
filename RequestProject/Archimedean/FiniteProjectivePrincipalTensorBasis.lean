import RequestProject.Archimedean.FiniteProjectivePrincipalBasis
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Free

/-! The finite-projective principal basis is transported to the literal
tensor-product localization. A rank-one quotient basis extends on the same
principal neighborhood, so the two local frames are produced together. -/

noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean
variable {R N Q : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]

 theorem finiteProjective_exists_principal_tensor_basis
    [Module.Finite R N] [Module.Projective R N] (p : PrimeSpectrum R) :
    ∃ r : R, r ∉ p.asIdeal ∧ ∃ n : ℕ,
      Nonempty (Module.Basis (Fin n) (Localization (Submonoid.powers r))
        (Localization (Submonoid.powers r) ⊗[R] N)) := by
  obtain ⟨r, hr, n, ⟨b⟩⟩ := finiteProjective_exists_principal_basis (M := N) p.asIdeal
  let A := Localization (Submonoid.powers r)
  let e : A ⊗[R] N ≃ₗ[A] LocalizedModule (Submonoid.powers r) N :=
    (IsLocalizedModule.isBaseChange (Submonoid.powers r) A
      (LocalizedModule.mkLinearMap (Submonoid.powers r) N)).equiv
  exact ⟨r, hr, n, ⟨b.map e.symm⟩⟩

 theorem finiteProjective_rankOne_exists_common_principal_bases
    [Module.Finite R N] [Module.Projective R N]
    (p : PrimeSpectrum R) (q : Module.Basis (Fin 1) R Q) :
    ∃ r : R, r ∉ p.asIdeal ∧ ∃ n : ℕ,
      Nonempty (Module.Basis (Fin n) (Localization (Submonoid.powers r))
        (Localization (Submonoid.powers r) ⊗[R] N)) ∧
      Nonempty (Module.Basis (Fin 1) (Localization (Submonoid.powers r))
        (Localization (Submonoid.powers r) ⊗[R] Q)) := by
  obtain ⟨r, hr, n, b⟩ := finiteProjective_exists_principal_tensor_basis (N := N) p
  exact ⟨r, hr, n, b, ⟨Algebra.TensorProduct.basis (Localization (Submonoid.powers r)) q⟩⟩

end ArithCoh.Archimedean
