import RequestProject.Parshin.PrymBoundaryAnalytic.CollarCoordinateGram
import RequestProject.Parshin.PrymBoundaryAnalytic.ResidueGram

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators ComplexOrder
open Filter Topology

namespace ArithCoh.Parshin.PrymBoundaryAnalytic
open PrymOneNodeMetric

/-- Regular matrix derived from the actual polarized collar integral. -/
def finiteCollarRegularGram {N : ℕ} (f g : Fin 2 → Fin N → ℂ) (ρ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  (Real.pi : ℂ) * ∑ n : Fin N,
    (f j n * star (f i n) + g j n * star (g i n)) *
      (((1 - ρ ^ (2 * (n.val + 1))) / (n.val + 1) : ℝ) : ℂ)

theorem finiteCollarRegularGram_continuous {N : ℕ} (f g : Fin 2 → Fin N → ℂ) :
    Continuous (finiteCollarRegularGram f g) := by
  apply continuous_matrix
  intro i j
  unfold finiteCollarRegularGram
  fun_prop

/-- Identification with the previously proved residue matrix expression
uses the actual integral formula; it is not a geometric metric assumption. -/
theorem finiteCollarGram_eq_residueGram {N : ℕ} (r : ℂ)
    (f g : Fin 2 → Fin N → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    collarCoordinateGram ![r,0] f g (-Real.log ρ) =
      residueGram (Real.sqrt (-Real.log ρ)) (2 * Real.pi * Complex.normSq r)
        (finiteCollarRegularGram f g ρ) := by
  have hl : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ₁)
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [collarCoordinateGram, collarGram_log_radius _ _ _ _ _ _ ρ hρ,
    residueGram, Real.sq_sqrt hl, finiteCollarRegularGram,
    Complex.mul_conj, Complex.ofReal_mul]
  all_goals ring

/-- Normalization of a genuine two-dimensional finite collar Gram is now
a theorem. Neither its matrix limit nor its regular-remainder limit is an input. -/
theorem finiteCollarHodge_normalized_limit {N : ℕ} (r : ℂ)
    (f g : Fin 2 → Fin N → ℂ) :
    Tendsto (fun ρ : ℝ =>
      hodgeScale (Real.sqrt (-Real.log ρ))⁻¹ *
        collarCoordinateGram ![r,0] f g (-Real.log ρ) *
      hodgeScale (Real.sqrt (-Real.log ρ))⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (Matrix.diagonal ![(2 * Real.pi * Complex.normSq r : ℝ),
        finiteCollarRegularGram f g 0 1 1])) := by
  have hb := (finiteCollarRegularGram_continuous f g).tendsto 0
  have ht := residueGram_normalized_limit
    (fun ρ : ℝ => Real.sqrt (-Real.log ρ)) (2 * Real.pi * Complex.normSq r)
    (finiteCollarRegularGram f g) (finiteCollarRegularGram f g 0)
    (log_neck_scale_tendsto (fun ρ : ℝ => ρ) tendsto_id)
    (hb.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have he : (fun ρ : ℝ =>
      hodgeScale (Real.sqrt (-Real.log ρ))⁻¹ *
        collarCoordinateGram ![r,0] f g (-Real.log ρ) *
      hodgeScale (Real.sqrt (-Real.log ρ))⁻¹) =ᶠ[𝓝[>] (0 : ℝ)]
    (fun ρ : ℝ => hodgeScale (Real.sqrt (-Real.log ρ))⁻¹ *
      residueGram (Real.sqrt (-Real.log ρ)) (2 * Real.pi * Complex.normSq r)
        (finiteCollarRegularGram f g ρ) * hodgeScale (Real.sqrt (-Real.log ρ))⁻¹) := by
    have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ρ < 1 :=
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with ρ hρ hρ₁
    rw [finiteCollarGram_eq_residueGram r f g ρ hρ hρ₁.le]
  exact ht.congr' he.symm

def finiteCollarRegularNorm {N : ℕ} (a b : Fin N → ℂ) : ℝ :=
  Real.pi * ∑ n : Fin N,
    (Complex.normSq (a n) + Complex.normSq (b n)) / (n.val + 1)

theorem finiteCollarRegularGram_diagonal {N : ℕ} (f g : Fin 2 → Fin N → ℂ)
    (i : Fin 2) :
    finiteCollarRegularGram f g 0 i i = (finiteCollarRegularNorm (f i) (g i) : ℂ) := by
  simp [finiteCollarRegularGram, finiteCollarRegularNorm,
    Complex.mul_conj, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,
    div_eq_mul_inv]

theorem finiteCollarRegularNorm_pos {N : ℕ} (a b : Fin N → ℂ)
    (h : ∃ n, a n ≠ 0 ∨ b n ≠ 0) : 0 < finiteCollarRegularNorm a b := by
  unfold finiteCollarRegularNorm
  apply mul_pos Real.pi_pos
  apply Finset.sum_pos'
  · intro n hn
    exact div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (by positivity)
  · obtain ⟨n, hn⟩ := h
    refine ⟨n, Finset.mem_univ _, div_pos ?_ (by positivity)⟩
    rcases hn with ha | hb
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ha) (Complex.normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hb)

/-- Both limiting diagonal entries are proved positive from actual residue
and regular coefficient data. No positive Hodge limit is an assumption. -/
theorem finiteCollarHodge_limit_posDef {N : ℕ} (r : ℂ)
    (f g : Fin 2 → Fin N → ℂ) (hr : r ≠ 0)
    (h : ∃ n, f 1 n ≠ 0 ∨ g 1 n ≠ 0) :
    (Matrix.diagonal ![((2 * Real.pi * Complex.normSq r : ℝ) : ℂ),
      finiteCollarRegularGram f g 0 1 1]).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · apply RCLike.pos_iff.mpr
    refine ⟨?_, by simp⟩
    simpa using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
      (Complex.normSq_pos.mpr hr)
  · rw [finiteCollarRegularGram_diagonal]
    exact RCLike.pos_iff.mpr
      ⟨by simpa using finiteCollarRegularNorm_pos (f 1) (g 1) h, by simp⟩

/-- The symmetric-square normalization is derived for the actual finite
collar integral, rather than receiving a Hodge-matrix limit as a hypothesis. -/
theorem finiteCollarSquare_normalized_limit {N : ℕ} (r : ℂ)
    (f g : Fin 2 → Fin N → ℂ) :
    let κ := 2 * Real.pi * Complex.normSq r
    let h := finiteCollarRegularNorm (f 1) (g 1)
    Tendsto (fun ρ : ℝ => squareScale (Real.sqrt (-Real.log ρ))⁻¹ *
      symmetricSquareGram (collarCoordinateGram ![r,0] f g (-Real.log ρ)) *
      squareScale (Real.sqrt (-Real.log ρ))⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (Matrix.diagonal ![((κ^2 : ℝ) : ℂ),((κ*h/2 : ℝ) : ℂ),((h^2 : ℝ) : ℂ)])) := by
  dsimp only
  apply normalized_square_gram_limit
  simpa only [finiteCollarRegularGram_diagonal] using finiteCollarHodge_normalized_limit r f g

/-- Inverse symmetric-square Gram convergence for the actual collar basis,
with all positivity proved from its nonzero coefficients. -/
theorem finiteCollarSquare_inverse_limit {N : ℕ} (r : ℂ)
    (f g : Fin 2 → Fin N → ℂ) (hr : r ≠ 0)
    (hreg : ∃ n, f 1 n ≠ 0 ∨ g 1 n ≠ 0) :
    let κ := 2 * Real.pi * Complex.normSq r
    let h := finiteCollarRegularNorm (f 1) (g 1)
    Tendsto (fun ρ : ℝ => (squareScale (Real.sqrt (-Real.log ρ))⁻¹ *
      symmetricSquareGram (collarCoordinateGram ![r,0] f g (-Real.log ρ)) *
      squareScale (Real.sqrt (-Real.log ρ))⁻¹)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (Matrix.diagonal ![((κ^2 : ℝ) : ℂ),((κ*h/2 : ℝ) : ℂ),((h^2 : ℝ) : ℂ)])⁻¹) := by
  dsimp only
  apply matrix_inverse_tendsto _ _ (finiteCollarSquare_normalized_limit r f g)
  apply Matrix.PosDef.isUnit
  apply square_limit_posDef
  · exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
      (Complex.normSq_pos.mpr hr)
  · exact finiteCollarRegularNorm_pos (f 1) (g 1) hreg

end ArithCoh.Parshin.PrymBoundaryAnalytic
