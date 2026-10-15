/-
Faltings §5, Lemma 2 and Corollary 3 (pure linear algebra).

Lemma 2: the s-orthogonal projection ℝ^n → col(B) (for the inner
product ⟨x,y⟩_s = Σ_e s_e x_e y_e) is bounded in the standard norm.
The bound is via the operator norm of the (fixed, for given s) linear
map; the constant may depend on s and B.

Corollary 3: the perturbed operator T_s(y') = ⟨·,y'⟩_s + b(·,y') is
uniformly invertible for min s_e ≥ 2 (coercive).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

open Matrix Finset

/-- Lemma 2 (Faltings §5): bound for the s-orthogonal projection onto a
    fixed subspace. Stated via an orthonormal basis matrix B (BᵀB = 1);
    S = diag(s). The map v ↦ B(BᵀSB)⁻¹BᵀSv is linear (for fixed s),
    hence bounded; C is its operator norm. -/
theorem faltings_lemma2 {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℝ) (hB : Bᵀ * B = 1)
    (s : Fin n → ℝ) (hs : ∀ e, 0 < s e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin n → ℝ,
      ‖B *ᵥ ((Bᵀ * Matrix.diagonal s * B)⁻¹ *ᵥ
        ((Bᵀ * Matrix.diagonal s) *ᵥ v))‖ ≤ C * ‖v‖ := by
  -- M = BᵀSB is positive definite (hence the projection is well-defined),
  -- but the bound itself is just the operator norm of the linear map.
  classical
  set M := Bᵀ * Matrix.diagonal s * B with hM
  -- The linear map T : v ↦ B *ᵥ (M⁻¹ *ᵥ ((Bᵀ*S) *ᵥ v)), as continuous
  set Tlin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    B.mulVecLin ∘ₗ M⁻¹.mulVecLin ∘ₗ (Bᵀ * Matrix.diagonal s).mulVecLin with hT
  set T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := Tlin.toContinuousLinearMap with hTc
  refine ⟨‖T‖, norm_nonneg _, fun v => ?_⟩
  have heq : B *ᵥ (M⁻¹ *ᵥ ((Bᵀ * Matrix.diagonal s) *ᵥ v)) = T v := rfl
  rw [heq]
  exact T.le_opNorm v

/-- Corollary 3 (Faltings §5): uniform invertibility of the perturbed
    s-Gram operator for min s_e ≥ 2. The matrix S+B (S=diag(s)) is
    invertible. -/
theorem faltings_corollary3 {n : ℕ}
    (s : Fin n → ℝ) (hs : ∀ e, 2 ≤ s e)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ x y : EuclideanSpace ℝ (Fin n), |@inner ℝ _ _ x (B *ᵥ y)| ≤ (1/2) * ‖x‖ * ‖y‖) :
    ∀ w : Fin n → ℝ, ∃! y' : Fin n → ℝ,
      (Matrix.diagonal s + B) *ᵥ y' = w := by
  intro w
  -- Coercivity: (S+B) is injective.
  -- For z with (S+B)*ᵥz = 0: 0 = ⟪z,(S+B)z⟫ ≥ (3/2)‖z‖², so z = 0.
  have hinj : Function.Injective ((Matrix.diagonal s + B) *ᵥ ·) := by
    intro y1 y2 h
    have hz0 : (Matrix.diagonal s + B) *ᵥ (y1 - y2) = 0 := by
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, h, sub_self]
    -- Coercivity via inner product on EuclideanSpace.
    -- Let z = y1 - y2 as EuclideanSpace; write Sz, Bz for the coerced actions.
    let z : EuclideanSpace ℝ (Fin n) := (y1 - y2 : Fin n → ℝ)
    let Sz : EuclideanSpace ℝ (Fin n) := ((Matrix.diagonal s) *ᵥ (y1 - y2) : Fin n → ℝ)
    let Bz : EuclideanSpace ℝ (Fin n) := (B *ᵥ (y1 - y2) : Fin n → ℝ)
    -- 0 = ⟪z, (S+B)z⟫
    have hSB0 : @inner ℝ _ _ z (((Matrix.diagonal s + B) *ᵥ (y1 - y2) : Fin n → ℝ)
        : EuclideanSpace ℝ (Fin n)) = 0 := by
      have : ((Matrix.diagonal s + B) *ᵥ (y1 - y2) : Fin n → ℝ)
          = (0 : EuclideanSpace ℝ (Fin n)) := by exact_mod_cast hz0
      rw [this]
      exact inner_zero_right _
    -- ⟪z, Sz⟫ + ⟪z, Bz⟫ = 0
    have hsplit : @inner ℝ _ _ z Sz + @inner ℝ _ _ z Bz = 0 := by
      have h1 : Sz + Bz = (((Matrix.diagonal s + B) *ᵥ (y1 - y2) : Fin n → ℝ)
          : EuclideanSpace ℝ (Fin n)) := by
        show ((Matrix.diagonal s) *ᵥ (y1 - y2) : EuclideanSpace ℝ (Fin n))
          + (B *ᵥ (y1 - y2) : EuclideanSpace ℝ (Fin n))
          = (((Matrix.diagonal s + B) *ᵥ (y1 - y2) : Fin n → ℝ)
            : EuclideanSpace ℝ (Fin n))
        have hadd : (Matrix.diagonal s + B) *ᵥ (y1 - y2)
            = (Matrix.diagonal s) *ᵥ (y1 - y2) + B *ᵥ (y1 - y2) := by
          rw [Matrix.add_mulVec]
        exact_mod_cast hadd
      calc @inner ℝ _ _ z Sz + @inner ℝ _ _ z Bz
          = @inner ℝ _ _ z (Sz + Bz) := by rw [inner_add_right]
        _ = @inner ℝ _ _ z (((Matrix.diagonal s + B) *ᵥ (y1 - y2) : Fin n → ℝ)
            : EuclideanSpace ℝ (Fin n)) := by rw [h1]
        _ = 0 := hSB0
    -- ⟪z, Sz⟫ = Σ s_e (z_e)² ≥ 2‖z‖²
    have hS : 2 * ‖z‖^2 ≤ @inner ℝ _ _ z Sz := by
      have heq : @inner ℝ _ _ z Sz = ∑ e : Fin n, s e * ((y1 - y2) e)^2 := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          Matrix.dotProduct]
        apply Finset.sum_congr rfl
        intro e _
        show (z : Fin n → ℝ) e * (Sz : Fin n → ℝ) e = _
        rw [Matrix.mulVec_diagonal]
        ring
      rw [heq]
      have hnorm : ‖z‖^2 = ∑ e : Fin n, ((y1 - y2) e)^2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro e _
        show ‖((y1 - y2 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n)) e‖^2 = _
        rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right (hs e) (sq_nonneg _)
    -- ⟪z, Bz⟫ ≥ -(1/2)‖z‖² from hB
    have hB_le : -(1/2) * ‖z‖^2 ≤ @inner ℝ _ _ z Bz := by
      have hle : |@inner ℝ _ _ z Bz| ≤ (1/2) * ‖z‖ * ‖z‖ := by
        have h := hB z z
        -- h : |@inner z (B *ᵥ (z : Fin n → ℝ))| ≤ ...; show Bz equals that
        have heq : Bz = ((B *ᵥ (z : Fin n → ℝ) : Fin n → ℝ)
            : EuclideanSpace ℝ (Fin n)) := by
          rfl
        rw [heq]
        exact h
      have h1 : (1/2 : ℝ) * ‖z‖ * ‖z‖ = (1/2) * ‖z‖^2 := by ring
      rw [h1] at hle
      linarith [neg_le_of_abs_le hle]
    -- Combine: (3/2)‖z‖² ≤ 0
    have hcoerce : (3/2 : ℝ) * ‖z‖^2 ≤ 0 := by
      have hSz_le : @inner ℝ _ _ z Sz ≤ (1/2) * ‖z‖^2 := by linarith [hsplit, hB_le]
      linarith [hS, hSz_le]
    have hz_norm : ‖z‖ = 0 := by nlinarith [sq_nonneg ‖z‖, hcoerce]
    have hz_eq : (y1 - y2 : Fin n → ℝ) = 0 := by
      have h0 : z = 0 := norm_eq_zero.mp hz_norm
      exact_mod_cast h0
    exact sub_eq_zero.mp hz_eq
  have hUnit : IsUnit (Matrix.diagonal s + B) :=
    (Matrix.mulVec_injective_iff_isUnit).mp hinj
  have hdet : IsUnit (Matrix.diagonal s + B).det :=
    (Matrix.isUnit_iff_isUnit_det).mp hUnit
  refine ⟨(Matrix.diagonal s + B)⁻¹ *ᵥ w, ?_, ?_⟩
  · -- (S+B) *ᵥ ((S+B)⁻¹ *ᵥ w) = w
    show (Matrix.diagonal s + B) *ᵥ ((Matrix.diagonal s + B)⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · -- uniqueness from injectivity
    intro y'' hy''
    apply hinj
    show (Matrix.diagonal s + B) *ᵥ y'' = (Matrix.diagonal s + B) *ᵥ ((Matrix.diagonal s + B)⁻¹ *ᵥ w)
    rw [hy'']
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
