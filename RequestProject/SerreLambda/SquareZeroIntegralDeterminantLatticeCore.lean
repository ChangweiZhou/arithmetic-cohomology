module

public import RequestProject.SerreLambda.SquareZeroIntegralDeterminantScalar

/-!
# Square-zero shears on the actual integral determinant lattice

This applies the checked generic-fibre scalar to the existing integral
`integralDeterminantEquiv`. The only carrier identifications are the literal
`IntegralDeterminantData.lattice_eq`; no scalar, lattice isomorphism or free
integral basis is chosen. The original geometric two-order specialization
remains a separate consumer.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.SerreLambda
open ArithCoh.DRR

variable {R K M : Type*}
  [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The existing integral determinant map, on the literal lattice retained by p. -/
def integralDeterminantDataAutomorphism
    (p : IntegralDeterminantData R K M) (e : M ≃ₗ[R] M) :
    (p.lattice : Submodule R K) ≃ₗ[R] (p.lattice : Submodule R K) :=
  let c := LinearEquiv.ofEq (p.lattice : Submodule R K)
    (detIdeal p.basis (canLattice R K M)) p.lattice_eq
  c.trans ((integralDeterminantEquiv p.basis p.basis
    (baseChangeEquiv (K := K) e)
    (canLattice R K M) (canLattice R K M)
    (canLattice_map_baseChangeEquiv (K := K) e)).trans c.symm)

/-- Exact coordinate action on every integral lattice element. -/
theorem integralDeterminantDataAutomorphism_apply
    (p : IntegralDeterminantData R K M) (e : M ≃ₗ[R] M)
    (x : (p.lattice : Submodule R K)) :
    (integralDeterminantDataAutomorphism p e x : K) =
      determinantScalar p.basis p.basis (baseChangeEquiv (K := K) e) * (x : K) := by
  simp only [integralDeterminantDataAutomorphism, LinearEquiv.trans_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply,
    integralDeterminantEquiv_apply]

/-- The actual integral determinant-lattice automorphism is the identity,
including for finite projective modules without an integral free basis. -/
theorem integralDeterminantDataAutomorphism_one_add_squareZero
    (p : IntegralDeterminantData R K M)
    (s : M →ₗ[R] M) (hs : s.comp s = 0)
    (e : M ≃ₗ[R] M) (he : e.toLinearMap = LinearMap.id + s) :
    integralDeterminantDataAutomorphism p e =
      LinearEquiv.refl R (p.lattice : Submodule R K) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change (integralDeterminantDataAutomorphism p e x : K) = (x : K)
  rw [integralDeterminantDataAutomorphism_apply,
    determinantScalar_one_add_squareZero p s hs e he, one_mul]

end ArithCoh.SerreLambda
