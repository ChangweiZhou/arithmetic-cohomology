module

public import RequestProject.FiniteHermitian.AcyclicTransport
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.NormNum

/-!
# Finite orthogonal acyclic blocks

An actual invertible diagonal differential acts on `EuclideanSpace ℂ (Fin n)`.
Its determinant is computed from its action on the standard orthonormal basis,
and the norm formula is then deduced from the exterior/tensor acyclic contraction.

Every index in `Fin n` is one complex block, counted once. Repeated values are
allowed and are counted at their distinct indices. The positive spectral formula
concerns the norm; the separate squared-norm theorem has the full inverse product.
All products here are finite. No geometric cutoff, regularized determinant,
analytic torsion, or Gaussian volume is constructed or asserted.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace ArithCoh.FiniteHermitian

def scalarBlockEquiv (s : ℂ) (hs : s ≠ 0) : ℂ ≃ₗ[ℂ] ℂ where
  toFun z := s * z
  invFun z := s⁻¹ * z
  left_inv z := by simp [hs]
  right_inv z := by simp [hs]
  map_add' x y := mul_add s x y
  map_smul' c z := by simp [mul_left_comm]

/-- The diagonal differential, constructed as an actual linear equivalence
on the Hermitian direct sum of `n` one-dimensional complex blocks. -/
def diagonalDifferential {n : ℕ} (s : Fin n → ℂ) (hs : ∀ i, s i ≠ 0) :
    EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).trans
    ((LinearEquiv.piCongrRight fun i => scalarBlockEquiv (s i) (hs i)).trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm)

@[simp]
theorem diagonalDifferential_apply {n : ℕ} (s : Fin n → ℂ)
    (hs : ∀ i, s i ≠ 0) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    diagonalDifferential s hs x i = s i * x i := rfl

/-- Each standard orthonormal basis vector is scaled by its own block entry. -/
@[simp]
theorem diagonalDifferential_basis {n : ℕ} (s : Fin n → ℂ)
    (hs : ∀ i, s i ≠ 0) (i : Fin n) :
    diagonalDifferential s hs (EuclideanSpace.basisFun (Fin n) ℂ i) =
      s i • EuclideanSpace.basisFun (Fin n) ℂ i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [EuclideanSpace.basisFun_apply]
  · simp [EuclideanSpace.basisFun_apply, h]

/-- The matrix is computed from the actual differential in orthonormal bases. -/
theorem diagonalDifferential_matrix {n : ℕ} (s : Fin n → ℂ)
    (hs : ∀ i, s i ≠ 0) :
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix
        (fun i => diagonalDifferential s hs
          ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis i)) =
      Matrix.diagonal s := by
  ext i j
  change (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.repr
      (diagonalDifferential s hs (EuclideanSpace.basisFun (Fin n) ℂ j)) i = _
  rw [diagonalDifferential_basis, map_smul]
  change s j * (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.repr
      ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis j) i = _
  rw [Module.Basis.repr_self_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

/-- No determinant factor is supplied: this is the determinant of the actual
diagonal differential, computed by `Matrix.det_diagonal`. -/
theorem differentialDeterminant_diagonal {n : ℕ} (s : Fin n → ℂ)
    (hs : ∀ i, s i ≠ 0) :
    differentialDeterminant
        (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
        (diagonalDifferential s hs) = ∏ i, s i := by
  rw [differentialDeterminant, Module.Basis.det_apply,
    diagonalDifferential_matrix, Matrix.det_diagonal]

/-- The finite-block norm is deduced from the actual acyclic determinant map. -/
theorem transportedAcyclicNorm_diagonal {n : ℕ} (s : Fin n → ℂ)
    (hs : ∀ i, s i ≠ 0) :
    transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin n) ℂ)
        (EuclideanSpace.basisFun (Fin n) ℂ)
        (diagonalDifferential s hs) 1 = (∏ i, ‖s i‖)⁻¹ := by
  rw [transportedAcyclicNorm_one, differentialDeterminant_diagonal,
    Complex.norm_prod]

/-- The squared norm has the inverse product of squared block norms. -/
theorem transportedAcyclicNorm_diagonal_sq {n : ℕ} (s : Fin n → ℂ)
    (hs : ∀ i, s i ≠ 0) :
    (transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin n) ℂ)
        (EuclideanSpace.basisFun (Fin n) ℂ)
        (diagonalDifferential s hs) 1) ^ 2 = (∏ i, ‖s i‖ ^ 2)⁻¹ := by
  rw [transportedAcyclicNorm_diagonal, inv_pow, Finset.prod_pow]

/-- Two distinct orthogonal complex blocks with differential entries `2` and `3`. -/
def twoBlockScales : Fin 2 → ℂ := fun i => if i = 0 then 2 else 3

theorem twoBlockScales_ne_zero (i : Fin 2) : twoBlockScales i ≠ 0 := by
  by_cases h : i = 0 <;> simp [twoBlockScales, h]

/-- The actual two-block differential has determinant `6`. -/
theorem differentialDeterminant_twoBlocks :
    differentialDeterminant
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (diagonalDifferential twoBlockScales twoBlockScales_ne_zero) = 6 := by
  rw [differentialDeterminant_diagonal, Fin.prod_univ_two]
  norm_num [twoBlockScales]

/-- Regression: the norm of `1` for the genuine `(2, 3)` differential is `1/6`. -/
theorem transportedAcyclicNorm_twoBlocks :
    transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin 2) ℂ)
        (EuclideanSpace.basisFun (Fin 2) ℂ)
        (diagonalDifferential twoBlockScales twoBlockScales_ne_zero) 1 =
      (1 : ℝ) / 6 := by
  rw [transportedAcyclicNorm_one, differentialDeterminant_twoBlocks]
  norm_num

/-- Positive spectral data give nonzero complex differential entries. -/
theorem sqrtBlock_ne_zero {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i) (i : Fin n) : (Real.sqrt (lam i) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hlam i)))

/-- The actual positive spectral-block differential has entry `sqrt (lam i)`
at each complex index. Distinct indices encode all multiplicities explicitly. -/
def spectralDifferential {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) :
    EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  diagonalDifferential (fun i => (Real.sqrt (lam i) : ℂ)) (sqrtBlock_ne_zero lam hlam)

/-- The finite positive spectral formula for the norm, with one square root
for each complex block index. -/
theorem transportedAcyclicNorm_spectral {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i) :
    transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin n) ℂ)
        (EuclideanSpace.basisFun (Fin n) ℂ)
        (spectralDifferential lam hlam) 1 = (∏ i, Real.sqrt (lam i))⁻¹ := by
  unfold spectralDifferential
  rw [transportedAcyclicNorm_diagonal]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact Complex.norm_of_nonneg (Real.sqrt_nonneg (lam i))

/-- The squared norm, separately stated to avoid a factor-of-two convention
ambiguity, is the inverse product of the positive spectral entries. -/
theorem transportedAcyclicNorm_spectral_sq {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i) :
    (transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin n) ℂ)
        (EuclideanSpace.basisFun (Fin n) ℂ)
        (spectralDifferential lam hlam) 1) ^ 2 = (∏ i, lam i)⁻¹ := by
  rw [transportedAcyclicNorm_spectral, inv_pow, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact Real.sq_sqrt (hlam i).le

end ArithCoh.FiniteHermitian
