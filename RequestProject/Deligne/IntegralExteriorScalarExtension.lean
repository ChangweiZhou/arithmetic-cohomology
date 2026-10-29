import RequestProject.Deligne.IntegralExteriorDeterminant

/-! The exact ordered native determinant coordinate commutes with extension
of the generic field, including each actual complex embedding. This is an
algebraic SAME-map assertion; no metric normalization is inferred. -/
set_option autoImplicit false
noncomputable section
open TensorProduct exteriorPower
namespace ArithCoh.Deligne
variable {R K M : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M] {n : ℕ}
  (S : Type*) [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower R K S]

private theorem basisBaseChange_det (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (v : Fin n → K ⊗[R] M) :
    (b.baseChange S).det (fun i => (1 : S) ⊗ₜ[K] v i) = algebraMap K S (b.det v) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  change (b.baseChange S).repr ((1 : S) ⊗ₜ[K] v j) i =
    algebraMap K S (b.repr (v j) i)
  simp only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one,
    Matrix.map_apply]

/-- The WHOLE exterior/native coordinate square for scalar extension of
the generic field. It specializes to the actual complex embedding, through
the existing exterior base-change maps, with no freely chosen scalar. -/
theorem integralExteriorCoordinate_extension_square
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    ((alternatingMapLinearEquiv (b.baseChange S).det).restrictScalars R).comp
      (((extBCR (R := K) S n (M := K ⊗[R] M)).restrictScalars R).comp (extBCR K n)) =
    ((Algebra.linearMap K S).restrictScalars R).comp (integralExteriorCoordinate b) := by
  apply LinearMap.ext_on (ιMulti_span R n M)
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    extBCR_ιMulti, alternatingMapLinearEquiv_apply_ιMulti,
    integralExteriorCoordinate_wedge, Algebra.linearMap_apply]
  exact basisBaseChange_det S b _

end ArithCoh.Deligne
