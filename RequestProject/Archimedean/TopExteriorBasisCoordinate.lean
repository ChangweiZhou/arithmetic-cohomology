module

public import RequestProject.Archimedean.AlternatingMatrixAction

/-! Exact coordinates on the top exterior power of a genuinely free module.
The inverse sends one to the literal ordered wedge of the supplied basis. -/

@[expose] public noncomputable section

open Matrix Module
namespace ArithCoh.Archimedean

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {n : ℕ} (b : Module.Basis (Fin n) R M)

 theorem topExterior_basis_expansion (v : Fin n → M) :
    exteriorPower.ιMulti R n v = b.det v • exteriorPower.ιMulti R n b := by
  have h := exteriorPower_matrix_action n (b.toMatrix v).transpose b
  simpa only [Matrix.transpose_apply, Module.Basis.toMatrix_apply,
    Module.Basis.sum_repr, Matrix.det_transpose, ← Module.Basis.det_apply] using h

 def topExteriorBasisCoordinate : ExteriorAlgebra.exteriorPower R n M ≃ₗ[R] R := by
  let g := exteriorPower.alternatingMapLinearEquiv b.det
  let h : R →ₗ[R] ExteriorAlgebra.exteriorPower R n M :=
    LinearMap.id.smulRight (exteriorPower.ιMulti R n b)
  apply LinearEquiv.ofLinear g h
  · apply LinearMap.ext
    intro r
    simp [g, h, Module.Basis.det_self]
  · apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simpa [g, h, LinearMap.compAlternatingMap_apply] using
      (topExterior_basis_expansion b v).symm

 theorem topExteriorBasisCoordinate_wedge :
    topExteriorBasisCoordinate b (exteriorPower.ιMulti R n b) = 1 := by
  change exteriorPower.alternatingMapLinearEquiv b.det
    (exteriorPower.ιMulti R n b) = 1
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact Module.Basis.det_self b

 theorem topExteriorBasisCoordinate_symm_one :
    (topExteriorBasisCoordinate b).symm 1 = exteriorPower.ιMulti R n b := by
  apply (topExteriorBasisCoordinate b).injective
  simp [topExteriorBasisCoordinate_wedge]

end ArithCoh.Archimedean
