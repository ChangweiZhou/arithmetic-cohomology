module

public import RequestProject.FiniteHermitian.OrthogonalBlocks

/-! Spectral block formulas for an arbitrary actual differential with the
stated action in orthonormal bases. No existence of such bases or spectral
theorem for a general differential is assumed or asserted. -/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace ArithCoh.FiniteHermitian

section Algebraic

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {n : ℕ}

/-- The determinant of the actual map is computed from its proved basis action. -/
theorem differentialDeterminant_of_basis_action
    (b : Module.Basis (Fin n) ℂ V) (c : Module.Basis (Fin n) ℂ W)
    (d : V ≃ₗ[ℂ] W) (s : Fin n → ℂ)
    (hd : ∀ i, d (b i) = s i • c i) :
    differentialDeterminant b c d = ∏ i, s i := by
  unfold differentialDeterminant
  calc
    c.det (fun i => d (b i)) = c.det (fun i => s i • c i) :=
      congrArg c.det (funext hd)
    _ = (∏ i, s i) • c.det c := c.det.toMultilinearMap.map_smul_univ s c
    _ = ∏ i, s i := by rw [Module.Basis.det_self, smul_eq_mul, mul_one]

end Algebraic

section Hermitian

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}

theorem transportedAcyclicNorm_of_basis_action
    (e : OrthonormalBasis (Fin n) ℂ V) (f : OrthonormalBasis (Fin n) ℂ W)
    (d : V ≃ₗ[ℂ] W) (s : Fin n → ℂ)
    (hd : ∀ i, d (e i) = s i • f i) :
    transportedAcyclicNorm e f d 1 = (∏ i, ‖s i‖)⁻¹ := by
  rw [transportedAcyclicNorm_one]
  rw [differentialDeterminant_of_basis_action e.toBasis f.toBasis d s
    (fun i => by simpa only [OrthonormalBasis.coe_toBasis] using hd i)]
  rw [Complex.norm_prod]

/-- Actual positive spectral blocks contribute one inverse square root per
complex basis vector; the differential is not replaced by a numerical list. -/
theorem transportedAcyclicNorm_of_spectral_basis
    (e : OrthonormalBasis (Fin n) ℂ V) (f : OrthonormalBasis (Fin n) ℂ W)
    (d : V ≃ₗ[ℂ] W) (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (hd : ∀ i, d (e i) = (Real.sqrt (lam i) : ℂ) • f i) :
    transportedAcyclicNorm e f d 1 = (∏ i, Real.sqrt (lam i))⁻¹ := by
  rw [transportedAcyclicNorm_of_basis_action e f d _ hd]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact Complex.norm_of_nonneg (Real.sqrt_pos.mpr (hlam i)).le

theorem transportedAcyclicNorm_of_spectral_basis_sq
    (e : OrthonormalBasis (Fin n) ℂ V) (f : OrthonormalBasis (Fin n) ℂ W)
    (d : V ≃ₗ[ℂ] W) (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (hd : ∀ i, d (e i) = (Real.sqrt (lam i) : ℂ) • f i) :
    (transportedAcyclicNorm e f d 1) ^ 2 = (∏ i, lam i)⁻¹ := by
  rw [transportedAcyclicNorm_of_spectral_basis e f d lam hlam hd,
    inv_pow, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact Real.sq_sqrt (hlam i).le

end Hermitian
end ArithCoh.FiniteHermitian
