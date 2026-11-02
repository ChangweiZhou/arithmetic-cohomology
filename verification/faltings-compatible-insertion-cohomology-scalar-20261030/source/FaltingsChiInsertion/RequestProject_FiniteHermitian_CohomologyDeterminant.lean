module

public import FaltingsChiInsertion.RequestProject_FiniteHermitian_HarmonicDeterminant
public import FaltingsChiInsertion.RequestProject_FiniteHermitian_HarmonicCohomology

/-!
# The actual finite cohomology determinant line

The degree-one term here is the full quotient `W / range d`. Its proved
isometry with harmonic representatives supplies the actual determinant-line
comparison. Composing its inverse with the harmonic determinant transport
retains the actual cokernel in the target. All metrics come from the original
cochain metrics and the standard quotient norm; no scalar is supplied.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.FiniteHermitian

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {p q r : ℕ}

/-- The actual vector-space quotient comparison induces the determinant map,
with the existing inverse-dual convention in degree one. -/
def cohomologyToHarmonicDeterminant (d : V →ₗ[ℂ] W) :
    DetLine p q (H0 d) (W ⧸ LinearMap.range d) ≃ₗ[ℂ]
      DetLine p q (H0 d) (H1 d) :=
  detLineMap (LinearEquiv.refl ℂ (H0 d)) (cokernelHarmonicEquiv d)

/-- Actual determinant transport from cochains to kernel/full-cokernel
cohomology, through the proved orthogonal reduction and quotient comparison. -/
def cohomologyDeterminantEquiv (d : V →ₗ[ℂ] W)
    (bH0 : Module.Basis (Fin p) ℂ (H0 d))
    (bH1 : Module.Basis (Fin q) ℂ (H1 d))
    (bA : Module.Basis (Fin r) ℂ (A d))
    (bB : Module.Basis (Fin r) ℂ (B d)) :
    DetLine (p + r) (q + r) V W ≃ₗ[ℂ]
      DetLine p q (H0 d) (W ⧸ LinearMap.range d) :=
  (harmonicDeterminantEquiv d bH0 bH1 bA bB).trans
    (cohomologyToHarmonicDeterminant d).symm

theorem cohomologyDeterminantEquiv_basis_independent (d : V →ₗ[ℂ] W)
    (bH0 bH0' : Module.Basis (Fin p) ℂ (H0 d))
    (bH1 bH1' : Module.Basis (Fin q) ℂ (H1 d))
    (bA bA' : Module.Basis (Fin r) ℂ (A d))
    (bB bB' : Module.Basis (Fin r) ℂ (B d)) :
    cohomologyDeterminantEquiv d bH0 bH1 bA bB =
      cohomologyDeterminantEquiv d bH0' bH1' bA' bB' := by
  exact congrArg
    (fun e : DetLine (p + r) (q + r) V W ≃ₗ[ℂ] DetLine p q (H0 d) (H1 d) =>
      e.trans (cohomologyToHarmonicDeterminant d).symm)
    (harmonicDeterminantEquiv_basis_independent d bH0 bH0' bH1 bH1' bA bA' bB bB')

/-- The determinant-level quotient/harmonic square commutes as actual maps. -/
theorem cohomologyDeterminantEquiv_harmonic (d : V →ₗ[ℂ] W)
    (bH0 : Module.Basis (Fin p) ℂ (H0 d))
    (bH1 : Module.Basis (Fin q) ℂ (H1 d))
    (bA : Module.Basis (Fin r) ℂ (A d))
    (bB : Module.Basis (Fin r) ℂ (B d)) :
    (cohomologyDeterminantEquiv d bH0 bH1 bA bB).trans
        (cohomologyToHarmonicDeterminant d) =
      harmonicDeterminantEquiv d bH0 bH1 bA bB := by
  apply LinearEquiv.ext
  intro t
  simp only [cohomologyDeterminantEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

theorem cohomologyDeterminantEquiv_symm_apply (d : V →ₗ[ℂ] W)
    (bH0 : Module.Basis (Fin p) ℂ (H0 d))
    (bH1 : Module.Basis (Fin q) ℂ (H1 d))
    (bA : Module.Basis (Fin r) ℂ (A d))
    (bB : Module.Basis (Fin r) ℂ (B d))
    (y : DetLine p q (H0 d) (W ⧸ LinearMap.range d)) :
    (cohomologyDeterminantEquiv d bH0 bH1 bA bB).symm y =
      (harmonicDeterminantEquiv d bH0 bH1 bA bB).symm
        (cohomologyToHarmonicDeterminant d y) := rfl

/-- The cohomology metric uses the actual quotient/harmonic isometry.
Its definition contains neither the acyclic determinant nor its reciprocal. -/
def cohomologyDeterminantNorm (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (y : DetLine p q (H0 d) (W ⧸ LinearMap.range d)) : ℝ :=
  detLineNorm eH0 eH1 (cohomologyToHarmonicDeterminant d y)

theorem cohomologyDeterminantNorm_basis_independent (d : V →ₗ[ℂ] W)
    (eH0 eH0' : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 eH1' : OrthonormalBasis (Fin q) ℂ (H1 d))
    (y : DetLine p q (H0 d) (W ⧸ LinearMap.range d)) :
    cohomologyDeterminantNorm d eH0' eH1' y =
      cohomologyDeterminantNorm d eH0 eH1 y :=
  detLineNorm_basis_independent eH0 eH0' eH1 eH1' _

/-- The derived reciprocal differential determinant formula holds on the
actual kernel/full-cokernel determinant line, for any initial ON coordinates. -/
theorem cohomologyDeterminantEquiv_inverse_norm (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d))
    (eV : OrthonormalBasis (Fin (p + r)) ℂ V)
    (eW : OrthonormalBasis (Fin (q + r)) ℂ W)
    (y : DetLine p q (H0 d) (W ⧸ LinearMap.range d)) :
    detLineNorm eV eW
        ((cohomologyDeterminantEquiv d eH0.toBasis eH1.toBasis
          eA.toBasis eB.toBasis).symm y) =
      ‖differentialDeterminant eA.toBasis eB.toBasis (dA d)‖⁻¹ *
        cohomologyDeterminantNorm d eH0 eH1 y := by
  rw [cohomologyDeterminantEquiv_symm_apply]
  exact harmonicDeterminantEquiv_inverse_norm d eH0 eH1 eA eB eV eW
    (cohomologyToHarmonicDeterminant d y)

end ArithCoh.FiniteHermitian
