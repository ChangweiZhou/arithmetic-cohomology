import RequestProject.Archimedean.ConormalTensorAdjunctionNaturality

/-! Whole-map adjunction naturality for arbitrary source and target frames.
This is the actual overlap diagram, not a determinant-class equality. -/
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Archimedean
variable {R N M Q N' M' Q' : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]
  [AddCommGroup N'] [Module R N'] [AddCommGroup M'] [Module R M']
  [AddCommGroup Q'] [Module R Q'] {n : ℕ}
  (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)
  (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)
  (q : Module.Basis (Fin 1) R Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)
  (f' : N' →ₗ[R] M') (b' : Module.Basis (Fin n) R N') (g' : M' →ₗ[R] Q')
  (hExact' : Function.Exact f' g') (hg' : Function.Surjective g')
  (q' : Module.Basis (Fin 1) R Q') (e' : M' ≃ₗ[R] N' × Q')
  (hf' : ∀ x, e' (f' x) = (x, 0)) (he' : ∀ x, g' x = (e' x).2)
  (uN : N ≃ₗ[R] N') (uM : M ≃ₗ[R] M') (uQ : Q ≃ₗ[R] Q')
  (hN : ∀ x, uM (f x) = f' (uN x))
  (hQ : ∀ x, uQ (g x) = g' (uM x))

include hN hQ

/-- The two actual adjunction maps commute with a commuting diagram of
cotangent sequences. Target conormal, quotient and splitting choices are
arbitrary; none is assumed to be transported from the source choices. -/
theorem tensorAdjunction_naturality :
    (conormalTensorAdjunction f' b' g' hExact' hg' q' e' hf' he').toLinearMap ∘ₗ
      TensorProduct.map (exteriorPower.map n uN.symm.toLinearMap).dualMap
        (exteriorPower.map (n + 1) uM.toLinearMap) =
    uQ.toLinearMap ∘ₗ (conormalTensorAdjunction f b g hExact hg q e hf he).toLinearMap := by
  rw [conormalTensorAdjunction_basis_independent f' (b.map uN) g' hExact' hg' q' e' hf' he'
    b']
  apply TensorProduct.ext'
  intro φ w
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe]
  exact conormalTensorAdjunction_naturality_tmul f b g hExact hg q e hf he
    f' g' hExact' hg' q' e' hf' he' uN uM uQ hN hQ φ w

end ArithCoh.Jorgenson.OmegaAdjKaehler
