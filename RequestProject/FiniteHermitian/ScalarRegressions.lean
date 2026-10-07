module

public import RequestProject.FiniteHermitian.AcyclicTransport
public import Mathlib.Tactic.NormNum

/-! Concrete one-dimensional complexes, with the standard Hermitian metric.
The differential is multiplication by the specified nonzero complex number.
All norms below are obtained through the actual determinant trivialization. -/

@[expose] public section
noncomputable section

namespace ArithCoh.FiniteHermitian

def scalarOrthonormalBasis : OrthonormalBasis (Fin 1) ℂ ℂ :=
  OrthonormalBasis.singleton (Fin 1) ℂ

def scalarDifferential (s : ℂ) (hs : s ≠ 0) : ℂ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.smulOfNeZero ℂ ℂ s hs

@[simp] theorem scalarDifferential_apply (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    scalarDifferential s hs z = s * z := rfl

theorem scalarDifferential_on_basis (s : ℂ) (hs : s ≠ 0) :
    scalarDifferential s hs (scalarOrthonormalBasis 0) = s • scalarOrthonormalBasis 0 := by
  simp [scalarOrthonormalBasis, smul_eq_mul]

/-- The concrete nonzero scalar complex has its required actual line-map
formula and transported norm formula, with no supplied norm factor. -/
theorem scalarComplex_determinant_transport (s : ℂ) (hs : s ≠ 0) :
    acyclicTrivialization scalarOrthonormalBasis.toBasis scalarOrthonormalBasis.toBasis
        (scalarDifferential s hs)
        (detLineVector scalarOrthonormalBasis.toBasis scalarOrthonormalBasis.toBasis) = s ∧
      transportedAcyclicNorm scalarOrthonormalBasis scalarOrthonormalBasis
        (scalarDifferential s hs) 1 = ‖s‖⁻¹ :=
  transportedAcyclicNorm_rankOne scalarOrthonormalBasis scalarOrthonormalBasis
    (scalarDifferential s hs) s (scalarDifferential_on_basis s hs)

theorem scalarComplex_one_norm :
    transportedAcyclicNorm scalarOrthonormalBasis scalarOrthonormalBasis
      (scalarDifferential 1 one_ne_zero) 1 = 1 := by
  rw [(scalarComplex_determinant_transport 1 one_ne_zero).2]
  simp

theorem scalarComplex_two_norm :
    transportedAcyclicNorm scalarOrthonormalBasis scalarOrthonormalBasis
      (scalarDifferential 2 (by norm_num)) 1 = (2 : ℝ)⁻¹ := by
  rw [(scalarComplex_determinant_transport 2 (by norm_num)).2]
  norm_num

/-- Every complex unit phase preserves the transported unit norm. -/
theorem scalarComplex_unitPhase_norm (s : ℂ) (hs : s ≠ 0) (hunit : ‖s‖ = 1) :
    transportedAcyclicNorm scalarOrthonormalBasis scalarOrthonormalBasis
      (scalarDifferential s hs) 1 = 1 := by
  rw [(scalarComplex_determinant_transport s hs).2, hunit, inv_one]

theorem scalarComplex_I_norm :
    transportedAcyclicNorm scalarOrthonormalBasis scalarOrthonormalBasis
      (scalarDifferential Complex.I Complex.I_ne_zero) 1 = 1 :=
  scalarComplex_unitPhase_norm Complex.I Complex.I_ne_zero Complex.norm_I

end ArithCoh.FiniteHermitian
