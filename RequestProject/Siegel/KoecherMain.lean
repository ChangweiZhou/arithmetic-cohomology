import RequestProject.Siegel.KoecherGlobalMoves

/-! # Koecher constancy on `𝔥_g`, `g ≥ 2`

`siegel_koecher_const`: if `f` is holomorphic on `𝔥_g` (`SiegelHolo`) and invariant under
`Γ_g(N)` up to unimodular multipliers (`IsSiegelMultInv`), then `f` is constant.
Global step: `Z = i A Aᵀ + X₀` with `A Aᵀ = Im Z` (spectral theorem); the real part is removed
with `siegelG_shift_sum` (after diagonalising `A⁻¹ X₀ A⁻ᵀ`), the imaginary part with
`siegelG_scale_diag`.
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

theorem siegel_partner (hg : 2 ≤ g) (k : Fin g) : ∃ j : Fin g, j ≠ k := by
  by_cases hk : k.val = 0
  · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at hk; simp at hk⟩
  · exact ⟨⟨0, by omega⟩, fun h => hk (by rw [← h])⟩

theorem siegel_det_ne_zero_of_orth {O : Matrix (Fin g) (Fin g) ℝ} (hO : O * Oᵀ = 1) :
    O.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det hO
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem siegel_diag_sum (A : Matrix (Fin g) (Fin g) ℝ) (μ : Fin g → ℝ) :
    A * diagonal μ * Aᵀ = ∑ k, μ k • (A * single k k 1 * Aᵀ) := by
  have : diagonal μ = ∑ k, μ k • single k k (1:ℝ) := by
    rw [← sum_single_eq_diagonal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_single, smul_eq_mul, mul_one]
  rw [this, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Koecher constancy** (`g ≥ 2`): a holomorphic function on `𝔥_g` invariant under
`Γ_g(N)` up to unimodular multipliers is constant. -/
theorem siegel_koecher_const (hg : 2 ≤ g) {N : ℕ} (hN : 0 < N)
    {f : (Fin g → Fin g → ℂ) → ℂ} (hf : SiegelHolo f) (hm : IsSiegelMultInv N f) :
    ∀ Z ∈ siegelSpace g, f Z = f (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  have hpart := siegel_partner hg
  intro Z hZ
  set Y := Z.map Complex.im
  set X₀ := Z.map Complex.re
  have hX₀ : X₀ᵀ = X₀ := by
    ext a b; have := congrFun (congrFun hZ.1 a) b; simp only [Matrix.transpose_apply] at this
    simp [X₀, this]
  have hZe : Z = Complex.I • siegelCast Y + siegelCast X₀ := by
    ext a b; simp [Y, X₀]; rw [mul_comm]; exact (Complex.re_add_im _).symm.trans (by ring)
  have hY : Y.PosDef := hZ.2
  obtain ⟨O, hO, hYO⟩ := siegel_spectral hY.1
  set c : Fin g → ℝ := fun k => Real.sqrt (hY.1.eigenvalues k)
  have hc : ∀ k, 0 < c k := fun k => Real.sqrt_pos.mpr (hY.eigenvalues_pos k)
  set A := O * diagonal c
  have hAA : A * Aᵀ = Y := by
    rw [Matrix.transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal c),
      diagonal_mul_diagonal, ← Matrix.mul_assoc, hYO]
    congr 3; funext k; exact Real.mul_self_sqrt (hY.eigenvalues_pos k).le
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (siegel_det_ne_zero_of_orth hO)
      (Finset.prod_ne_zero_iff.mpr fun k _ => (hc k).ne')
  have h1 : f Z = siegelG f A X₀ := by rw [siegelG, hAA, ← hZe]
  -- real part
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  set S := A⁻¹ * X₀ * (A⁻¹)ᵀ
  have hS : S.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, hX₀, Matrix.mul_assoc]
  obtain ⟨Q, hQ, hSQ⟩ := siegel_spectral hS
  generalize hS.eigenvalues = μ at hSQ
  set A' := A * Q
  have hA'A' : A' * A'ᵀ = A * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul]
  have hA' : A'.det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero hA (siegel_det_ne_zero_of_orth hQ)
  have hX : X₀ = A' * diagonal μ * A'ᵀ := by
    have : X₀ = A * S * Aᵀ := by
      simp only [S, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAu, Matrix.one_mul]
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hAu,
        Matrix.transpose_one, Matrix.mul_one]
    rw [this, hSQ]; simp only [A', Matrix.transpose_mul, Matrix.mul_assoc]
  have h2 : siegelG f A X₀ = siegelG f A 0 := by
    have e : siegelG f A X₀ = siegelG f A' (0 + ∑ k, μ k • (A' * single k k 1 * A'ᵀ)) := by
      rw [zero_add, ← siegel_diag_sum, ← hX, siegelG, siegelG, hA'A']
    rw [e, siegelG_shift_sum hN hf hm hpart hA' _ _ (by simp), siegelG, siegelG, hA'A']
  -- imaginary part
  have h3 : siegelG f A 0 = siegelG f O 0 := by
    have := siegelG_scale_diag hN hf hm hpart (siegel_det_ne_zero_of_orth hO) hc Finset.univ
      (B := 0) (by simp)
    simpa [A] using this
  rw [h1, h2, h3, siegelG, hO, siegelCast_one]
  congr 1
  ext; simp

end ArithCoh.Siegel
