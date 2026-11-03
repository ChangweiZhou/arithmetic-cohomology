import RequestProject.Archimedean.ConormalAdjunctionNormalization

/-!
Naturality of the normalized conormal tensor adjunction under an actual
isomorphism of the conormal exact sequences.  The two arrow squares are the
only compatibility inputs.  No determinant or adjunction compatibility is
assumed.  The exterior ordering is the original normal block followed by the
quotient lift, so this transport introduces no additional permutation sign.

This generic owner is intended for specialization to the original geometric
restriction maps.  Its arrow-square hypotheses do not discharge those
geometric squares by themselves.
-/

noncomputable section
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {R N M Q N' M' Q' : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]
  [AddCommGroup N'] [Module R N'] [AddCommGroup M'] [Module R M']
  [AddCommGroup Q'] [Module R Q'] {n : ℕ}

/-- The actual inverse-dual normal determinant and covariant ambient
determinant map associated to two module equivalences. -/
def conormalAdjunctionSourceMap (n : ℕ) (eN : N ≃ₗ[R] N') (eM : M ≃ₗ[R] M') :
    (Module.Dual R (ExteriorAlgebra.exteriorPower R n N) ⊗[R]
      ExteriorAlgebra.exteriorPower R (n + 1) M) →ₗ[R]
    (Module.Dual R (ExteriorAlgebra.exteriorPower R n N') ⊗[R]
      ExteriorAlgebra.exteriorPower R (n + 1) M') :=
  TensorProduct.map (exteriorPower.map n eN.symm.toLinearMap).dualMap
    (exteriorPower.map (n + 1) eM.toLinearMap)

theorem inverseDualExterior_mapBasis
    (eN : N ≃ₗ[R] N') (b : Module.Basis (Fin n) R N)
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N)) :
    (exteriorPower.map n eN.symm.toLinearMap).dualMap φ
      (exteriorPower.ιMulti R n (b.map eN)) =
      φ (exteriorPower.ιMulti R n b) := by
  rw [LinearMap.dualMap_apply, exteriorPower.map_apply_ιMulti]
  congr 2
  funext j
  simp only [Function.comp_apply, Module.Basis.map_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

variable (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)
  (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)
  (q : Module.Basis (Fin 1) R Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)
  (f' : N' →ₗ[R] M') (g' : M' →ₗ[R] Q')
  (hExact' : Function.Exact f' g') (hg' : Function.Surjective g')
  (q' : Module.Basis (Fin 1) R Q') (e' : M' ≃ₗ[R] N' × Q')
  (hf' : ∀ x, e' (f' x) = (x, 0)) (he' : ∀ x, g' x = (e' x).2)
  (eN : N ≃ₗ[R] N') (eM : M ≃ₗ[R] M') (eQ : Q ≃ₗ[R] Q')
  (hi : ∀ x, eM (f x) = f' (eN x))
  (hq : ∀ x, eQ (g x) = g' (eM x))

include hi hq in
theorem conormalWedgeEquiv_natural (y : Q) :
    exteriorPower.map (n + 1) eM.toLinearMap
      (conormalWedgeEquiv f b g hExact hg q e hf he y) =
    conormalWedgeEquiv f' (b.map eN) g' hExact' hg' q' e' hf' he' (eQ y) := by
  obtain ⟨x, rfl⟩ := hg y
  rw [conormalWedgeEquiv_apply, hq,
    conormalWedgeEquiv_apply, exteriorPower.map_apply_ιMulti]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Function.comp_apply, Fin.snoc_last, LinearEquiv.coe_coe]
  · simp only [Function.comp_apply, Fin.snoc_castSucc,
      Module.Basis.map_apply, LinearEquiv.coe_coe]
    exact hi (b k)

include hi hq in
theorem conormalWedgeEquiv_symm_natural
    (w : ExteriorAlgebra.exteriorPower R (n + 1) M) :
    (conormalWedgeEquiv f' (b.map eN) g' hExact' hg' q' e' hf' he').symm
      (exteriorPower.map (n + 1) eM.toLinearMap w) =
    eQ ((conormalWedgeEquiv f b g hExact hg q e hf he).symm w) := by
  apply (conormalWedgeEquiv f' (b.map eN) g' hExact' hg' q' e' hf' he').injective
  rw [LinearEquiv.apply_symm_apply]
  simpa only [LinearEquiv.apply_symm_apply] using
    conormalWedgeEquiv_natural f b g hExact hg q e hf he
      f' g' hExact' hg' q' e' hf' he' eN eM eQ hi hq
      ((conormalWedgeEquiv f b g hExact hg q e hf he).symm w)

include hi hq in
theorem conormalTensorAdjunction_natural_mappedBasis :
    (conormalTensorAdjunction f' (b.map eN) g' hExact' hg' q' e' hf' he').toLinearMap.comp
      (conormalAdjunctionSourceMap n eN eM) =
    eQ.toLinearMap.comp
      (conormalTensorAdjunction f b g hExact hg q e hf he).toLinearMap := by
  apply TensorProduct.ext'
  intro φ w
  simp only [LinearMap.comp_apply, conormalAdjunctionSourceMap,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, conormalTensorAdjunction_tmul]
  rw [inverseDualExterior_mapBasis, conormalWedgeEquiv_symm_natural
    f b g hExact hg q e hf he f' g' hExact' hg' q' e' hf' he' eN eM eQ hi hq]
  exact (eQ.map_smul _ _).symm

include hi hq in
/-- Full naturality, including independent normal-basis choices on the two
sides.  Quotient bases and splittings remain only the existing bijectivity
witnesses in `conormalTensorAdjunction`. -/
theorem conormalTensorAdjunction_natural
    (b' : Module.Basis (Fin n) R N') :
    (conormalTensorAdjunction f' b' g' hExact' hg' q' e' hf' he').toLinearMap.comp
      (conormalAdjunctionSourceMap n eN eM) =
    eQ.toLinearMap.comp
      (conormalTensorAdjunction f b g hExact hg q e hf he).toLinearMap := by
  rw [conormalTensorAdjunction_basis_independent f' (b.map eN)
    g' hExact' hg' q' e' hf' he' b']
  exact conormalTensorAdjunction_natural_mappedBasis
    f b g hExact hg q e hf he f' g' hExact' hg' q' e' hf' he' eN eM eQ hi hq

end ArithCoh.Archimedean
