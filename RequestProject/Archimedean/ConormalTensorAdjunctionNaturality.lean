import RequestProject.Archimedean.ConormalAdjunctionNormalization

/-! The normalized conormal tensor adjunction commutes with an isomorphism
of the original exact sequences. This supplies the map-level overlap law:
the conormal determinant is transported contravariantly and the ambient
determinant covariantly. The quotient map is fixed by the commuting square,
not chosen to make the adjunction diagram commute. -/

noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {R N M Q N' M' Q' : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]
  [AddCommGroup N'] [Module R N'] [AddCommGroup M'] [Module R M']
  [AddCommGroup Q'] [Module R Q'] {n : ℕ}
  (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)
  (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)
  (q : Module.Basis (Fin 1) R Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)
  (f' : N' →ₗ[R] M') (g' : M' →ₗ[R] Q')
  (hExact' : Function.Exact f' g') (hg' : Function.Surjective g')
  (q' : Module.Basis (Fin 1) R Q') (e' : M' ≃ₗ[R] N' × Q')
  (hf' : ∀ x, e' (f' x) = (x, 0)) (he' : ∀ x, g' x = (e' x).2)
  (uN : N ≃ₗ[R] N') (uM : M ≃ₗ[R] M') (uQ : Q ≃ₗ[R] Q')
  (hN : ∀ x, uM (f x) = f' (uN x))
  (hQ : ∀ x, uQ (g x) = g' (uM x))

include hN hQ

theorem conormalTensorAdjunction_naturality_lift
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N)) (x : M) :
    conormalTensorAdjunction f' (b.map uN) g' hExact' hg' q' e' hf' he'
      ((φ.comp (exteriorPower.map n uN.symm.toLinearMap)) ⊗ₜ[R]
        exteriorPower.map (n + 1) uM.toLinearMap
          (exteriorPower.ιMulti R (n + 1) (Fin.snoc (fun j => f (b j)) x))) =
      uQ (conormalTensorAdjunction f b g hExact hg q e hf he
        (φ ⊗ₜ[R] exteriorPower.ιMulti R (n + 1)
          (Fin.snoc (fun j => f (b j)) x))) := by
  have hv : uM.toLinearMap ∘ Fin.snoc (fun j => f (b j)) x =
      Fin.snoc (fun j => f' ((b.map uN) j)) (uM x) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Function.comp_apply, Fin.snoc_last, LinearEquiv.coe_coe]
    · simp only [Function.comp_apply, Fin.snoc_castSucc, Module.Basis.map_apply,
        LinearEquiv.coe_coe]
      exact hN (b k)
  have hb : exteriorPower.map n uN.symm.toLinearMap
      (exteriorPower.ιMulti R n (b.map uN)) = exteriorPower.ιMulti R n b := by
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext j
    simp only [Function.comp_apply, Module.Basis.map_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [exteriorPower.map_apply_ιMulti, hv,
    conormalTensorAdjunction_lift, conormalTensorAdjunction_lift]
  simp only [LinearMap.comp_apply, hb, map_smul, hQ]

/-- Naturality on every actual determinant tensor, deduced from the
surjectivity of the original quotient and the literal wedge normalization. -/
theorem conormalTensorAdjunction_naturality_tmul
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N))
    (w : ExteriorAlgebra.exteriorPower R (n + 1) M) :
    conormalTensorAdjunction f' (b.map uN) g' hExact' hg' q' e' hf' he'
      ((φ.comp (exteriorPower.map n uN.symm.toLinearMap)) ⊗ₜ[R]
        exteriorPower.map (n + 1) uM.toLinearMap w) =
      uQ (conormalTensorAdjunction f b g hExact hg q e hf he (φ ⊗ₜ[R] w)) := by
  obtain ⟨y, rfl⟩ := (conormalWedgeEquiv f b g hExact hg q e hf he).surjective w
  obtain ⟨x, rfl⟩ := hg y
  rw [conormalWedgeEquiv_apply]
  exact conormalTensorAdjunction_naturality_lift f b g hExact hg q e hf he
    f' g' hExact' hg' q' e' hf' he' uN uM uQ hN hQ φ x

end ArithCoh.Archimedean
