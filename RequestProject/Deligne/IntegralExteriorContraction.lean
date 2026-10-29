import RequestProject.Deligne.IntegralExteriorDeterminant
import RequestProject.Deligne.HermitianCompare

/-! The SAME existing acyclic contraction, in actual native integral
lattice coordinates. The comparison acts on the finite-projective terms
of a complex, not generic H0/H1. No scalar-normalization square is input. -/
set_option autoImplicit false
noncomputable section
open TensorProduct exteriorPower
namespace ArithCoh.Deligne
open ArithCoh.DRR ArithCoh.SerreLambda
variable {R K P0 P1 : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1]
  [Module.Finite R P0] [Module.Projective R P0]
  [Module.Finite R P1] [Module.Projective R P1] {n0 n1 : ℕ}

/-- The existing detCx Hom carrier in literal native integral determinant
lattices, conjugated by the explicit ordered-wedge comparison. -/
def integralExteriorHomEquiv
    (b0 : Module.Basis (Fin n0) K (K ⊗[R] P0))
    (b1 : Module.Basis (Fin n1) K (K ⊗[R] P1)) :
    ((⋀[R]^n1 P1) →ₗ[R] (⋀[R]^n0 P0)) ≃ₗ[R]
      (detIdeal b1 (canLattice R K P1) →ₗ[R] detIdeal b0 (canLattice R K P0)) :=
  LinearEquiv.arrowCongr (integralExteriorDeterminantEquiv b1)
    (integralExteriorDeterminantEquiv b0)

/-- The WHOLE original acyclic contraction square in native integral
coordinates. Its scalar is the existing HermitianCompare contraction,
whose orientation is fixed by exterior(d) composed with ψ. -/
theorem integralExteriorHomEquiv_acyclic {n : ℕ}
    (b0 : Module.Basis (Fin n) K (K ⊗[R] P0))
    (b1 : Module.Basis (Fin n) K (K ⊗[R] P1))
    (hP1 : HasRank (R := R) P1 n) (d : P0 ≃ₗ[R] P1)
    (ψ : detCx (R := R) P0 P1 n n) :
    (integralDeterminantEquiv b0 b1 (baseChangeEquiv (K := K) d)
      (canLattice R K P0) (canLattice R K P1) (canLattice_map_baseChangeEquiv d)).toLinearMap.comp
      (integralExteriorHomEquiv b0 b1 ψ) =
      acyclicDet hP1 d ψ • LinearMap.id := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (integralExteriorDeterminantEquiv b1).surjective y
  change integralDeterminantEquiv b0 b1 (baseChangeEquiv (K := K) d)
    (canLattice R K P0) (canLattice R K P1) (canLattice_map_baseChangeEquiv d)
    (integralExteriorDeterminantEquiv b0
      (ψ ((integralExteriorDeterminantEquiv b1).symm (integralExteriorDeterminantEquiv b1 x)))) =
      acyclicDet hP1 d ψ • integralExteriorDeterminantEquiv b1 x
  rw [LinearEquiv.symm_apply_apply, integralExteriorDeterminantEquiv_transport,
    ← acyclicDet_spec hP1 d ψ x, map_smul]

/-- The same contraction equality in literal fraction-field coordinates;
there is no freely chosen correcting scalar. -/
theorem integralExteriorHomEquiv_acyclic_coordinate {n : ℕ}
    (b0 : Module.Basis (Fin n) K (K ⊗[R] P0))
    (b1 : Module.Basis (Fin n) K (K ⊗[R] P1))
    (hP1 : HasRank (R := R) P1 n) (d : P0 ≃ₗ[R] P1)
    (ψ : detCx (R := R) P0 P1 n n) (y : detIdeal b1 (canLattice R K P1)) :
    determinantScalar b0 b1 (baseChangeEquiv (K := K) d) *
      (integralExteriorHomEquiv b0 b1 ψ y : K) =
      algebraMap R K (acyclicDet hP1 d ψ) * (y : K) := by
  have h0 := LinearMap.congr_fun (integralExteriorHomEquiv_acyclic b0 b1 hP1 d ψ) y
  change integralDeterminantEquiv b0 b1 (baseChangeEquiv (K := K) d)
    (canLattice R K P0) (canLattice R K P1) (canLattice_map_baseChangeEquiv d)
    (integralExteriorHomEquiv b0 b1 ψ y) = acyclicDet hP1 d ψ • y at h0
  have h := congrArg (fun z : detIdeal b1 (canLattice R K P1) => (z : K)) h0
  change determinantScalar b0 b1 (baseChangeEquiv (K := K) d) *
    (integralExteriorHomEquiv b0 b1 ψ y : K) = acyclicDet hP1 d ψ • (y : K) at h
  simpa only [Algebra.smul_def] using h

end ArithCoh.Deligne
