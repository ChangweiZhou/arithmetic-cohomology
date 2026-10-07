import RequestProject.Parshin.PrymBoundaryAnalytic.HodgeFamilyLimit

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexOrder BigOperators

namespace ArithCoh.Parshin.PrymBoundaryAnalytic
open PrymOneNodeMetric

/-- Eventual domination of paired coefficients passes to their limiting
diagonal energies. A nontrivial filter is needed to deduce an inequality from
a limit; absolute summability of the limiting coefficients is not required. -/
theorem finiteRegularEnergy_of_paired_family_majorant {X : Type*}
    {l : Filter X} [l.NeBot]
    (f g : X → ℕ → ℂ) (f₀ g₀ : ℕ → ℂ) (bound : ℕ → ℝ)
    (hf : ∀ n, Tendsto (fun x => f x n) l (𝓝 (f₀ n)))
    (hg : ∀ n, Tendsto (fun x => g x n) l (𝓝 (g₀ n)))
    (hbound : ∀ᶠ x in l, ∀ n,
      ‖pairedCoefficients (f x) (f x) n‖ +
        ‖pairedCoefficients (g x) (g x) n‖ ≤ bound n)
    (hsum : Summable (fun n => bound n / (n+1))) :
    finiteRegularEnergy f₀ ∧ finiteRegularEnergy g₀ := by
  have hlim (n : ℕ) : ‖f₀ n‖^2 + ‖g₀ n‖^2 ≤ bound n := by
    apply le_of_tendsto (((hf n).norm.pow 2).add ((hg n).norm.pow 2))
    filter_upwards [hbound] with x hx
    simpa only [pairedCoefficients,norm_mul,Complex.norm_conj,pow_two] using hx n
  constructor
  · apply hsum.of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖f₀ n‖^2/(n+1))]
    exact div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right (sq_nonneg ‖g₀ n‖)).trans (hlim n)) (by positivity)
  · apply hsum.of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖g₀ n‖^2/(n+1))]
    exact div_le_div_of_nonneg_right
      ((le_add_of_nonneg_left (sq_nonneg ‖f₀ n‖)).trans (hlim n)) (by positivity)

/-- One nonzero regular mode contributes a strictly positive summand to the
computed energy. Weighted square summability suffices. -/
theorem boundedHodgeEnergy_pos_of_finite_energy_coefficient
    {Z : Type*} [MeasurableSpace Z]
    (f g : ℕ → ℂ) (μ : Measure Z) (h : Z → ℂ)
    (hf : finiteRegularEnergy f) (n : ℕ) (hn : f n ≠ 0) :
    0 < boundedHodgeEnergy f g μ h := by
  have ht : 0 < ∑' k : ℕ, ‖f k‖^2/(k+1) :=
    (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (by positivity)).trans_le
      (hf.le_tsum n (fun _ _ => by positivity))
  exact lt_of_lt_of_le (mul_pos Real.pi_pos
    (add_pos_of_pos_of_nonneg ht (tsum_nonneg (fun _ => by positivity))))
    (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _)))

theorem boundedHodgeEnergy_pos_of_finite_energy
    {Z : Type*} [MeasurableSpace Z]
    (f g : ℕ → ℂ) (μ : Measure Z) (h : Z → ℂ)
    (hf : finiteRegularEnergy f) (hg : finiteRegularEnergy g)
    (hreg : ∃ n, f n ≠ 0 ∨ g n ≠ 0) :
    0 < boundedHodgeEnergy f g μ h := by
  obtain ⟨n,hn⟩ := hreg
  rcases hn with hfn | hgn
  · exact boundedHodgeEnergy_pos_of_finite_energy_coefficient f g μ h hf n hfn
  · simpa only [boundedHodgeEnergy,add_comm] using
      boundedHodgeEnergy_pos_of_finite_energy_coefficient g f μ h hg n hgn

/-- The limiting Gram is positive definite from residue and regular-mode
data, using weighted energies rather than limiting coefficient ℓ¹ bounds. -/
theorem collarPatchHodge_limit_posDef_of_finite_energy
    {Z : Type*} [MeasurableSpace Z]
    (r : ℂ) (f g : Fin 2 → ℕ → ℂ) (μ : Measure Z) (h : Fin 2 → Z → ℂ)
    (hr : r ≠ 0) (hf : finiteRegularEnergy (f 1))
    (hg : finiteRegularEnergy (g 1))
    (hreg : ∃ n, f 1 n ≠ 0 ∨ g 1 n ≠ 0) :
    (Matrix.diagonal ![((2*Real.pi*Complex.normSq r : ℝ) : ℂ),
      ((boundedHodgeEnergy (f 1) (g 1) μ (h 1) : ℝ) : ℂ)]).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact RCLike.pos_iff.mpr ⟨by
      simpa using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
        (Complex.normSq_pos.mpr hr), by simp⟩
  · exact RCLike.pos_iff.mpr ⟨by
      simpa using boundedHodgeEnergy_pos_of_finite_energy
        (f 1) (g 1) μ (h 1) hf hg hreg, by simp⟩

/-- Raw family coefficient limits and paired domination prove strict
positivity of the computed limiting Gram. No positive-metric limit is assumed. -/
theorem collarPatchHodge_family_limit_posDef {X Z : Type*} [MeasurableSpace Z]
    {l : Filter X} [l.NeBot]
    (r : ℂ) (f g : X → Fin 2 → ℕ → ℂ)
    (f₀ g₀ : Fin 2 → ℕ → ℂ) (bound : Fin 2 → Fin 2 → ℕ → ℝ)
    (μ : Measure Z) (h₀ : Fin 2 → Z → ℂ)
    (hf : ∀ i n, Tendsto (fun x => f x i n) l (𝓝 (f₀ i n)))
    (hg : ∀ i n, Tendsto (fun x => g x i n) l (𝓝 (g₀ i n)))
    (hbound : ∀ᶠ x in l, ∀ i j n,
      ‖pairedCoefficients (f x i) (f x j) n‖ +
        ‖pairedCoefficients (g x i) (g x j) n‖ ≤ bound i j n)
    (hsum : ∀ i j, Summable (fun n => bound i j n / (n+1)))
    (hr : r ≠ 0) (hreg : ∃ n, f₀ 1 n ≠ 0 ∨ g₀ 1 n ≠ 0) :
    (Matrix.diagonal ![((2*Real.pi*Complex.normSq r : ℝ) : ℂ),
      ((boundedHodgeEnergy (f₀ 1) (g₀ 1) μ (h₀ 1) : ℝ) : ℂ)]).PosDef := by
  have he := finiteRegularEnergy_of_paired_family_majorant
    (fun x => f x 1) (fun x => g x 1) (f₀ 1) (g₀ 1) (bound 1 1)
    (hf 1) (hg 1) (hbound.mono (fun x hx => hx 1 1)) (hsum 1 1)
  exact collarPatchHodge_limit_posDef_of_finite_energy r f₀ g₀ μ h₀ hr he.1 he.2 hreg

/-- Inverse symmetric-square convergence for the actual varying-coefficient
integral family. Positivity is derived from its raw coefficient data. -/
theorem collarPatchHodge_family_square_inverse_limit {X Z : Type*}
    [MeasurableSpace Z] {l : Filter X} [l.NeBot] [l.IsCountablyGenerated]
    (ρ : X → ℝ) (r : ℂ) (f g : X → Fin 2 → ℕ → ℂ)
    (f₀ g₀ : Fin 2 → ℕ → ℂ) (bound : Fin 2 → Fin 2 → ℕ → ℝ)
    (μ : Measure Z) [IsFiniteMeasure μ]
    (h : X → Fin 2 → Z → ℂ) (h₀ : Fin 2 → Z → ℂ) (M : ℝ)
    (hρ : Tendsto ρ l (𝓝[>] 0))
    (hf_sum : ∀ x i, Summable (fun n => ‖f x i n‖))
    (hg_sum : ∀ x i, Summable (fun n => ‖g x i n‖))
    (hf : ∀ i n, Tendsto (fun x => f x i n) l (𝓝 (f₀ i n)))
    (hg : ∀ i n, Tendsto (fun x => g x i n) l (𝓝 (g₀ i n)))
    (hcoef_bound : ∀ᶠ x in l, ∀ i j n,
      ‖pairedCoefficients (f x i) (f x j) n‖ +
        ‖pairedCoefficients (g x i) (g x j) n‖ ≤ bound i j n)
    (hcoef_sum : ∀ i j, Summable (fun n => bound i j n / (n+1)))
    (hmeas : ∀ᶠ x in l, ∀ i, AEStronglyMeasurable (h x i) μ)
    (hpatch_bound : ∀ᶠ x in l, ∀ i, ∀ᵐ z ∂μ, ‖h x i z‖ ≤ M)
    (hpoint : ∀ i, ∀ᵐ z ∂μ, Tendsto (fun x => h x i z) l (𝓝 (h₀ i z)))
    (hr : r ≠ 0) (hreg : ∃ n, f₀ 1 n ≠ 0 ∨ g₀ 1 n ≠ 0) :
    let κ := 2*Real.pi*Complex.normSq r
    let b := boundedHodgeEnergy (f₀ 1) (g₀ 1) μ (h₀ 1)
    Tendsto (fun x =>
      (squareScale (Real.sqrt (-Real.log (ρ x)))⁻¹ *
        symmetricSquareGram (collarPatchHodgeGram r (f x) (g x) μ (h x) (ρ x)) *
      squareScale (Real.sqrt (-Real.log (ρ x)))⁻¹)⁻¹) l
      (𝓝 (Matrix.diagonal ![((κ^2 : ℝ) : ℂ),((κ*b/2 : ℝ) : ℂ),((b^2 : ℝ) : ℂ)])⁻¹) := by
  dsimp only
  apply matrix_inverse_tendsto _ _
    (collarPatchHodge_family_square_gram_limit ρ r f g f₀ g₀ bound μ h h₀ M
      hρ hf_sum hg_sum hf hg hcoef_bound hcoef_sum hmeas hpatch_bound hpoint)
  apply Matrix.PosDef.isUnit
  apply square_limit_posDef
  · exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
      (Complex.normSq_pos.mpr hr)
  · have he := finiteRegularEnergy_of_paired_family_majorant
      (fun x => f x 1) (fun x => g x 1) (f₀ 1) (g₀ 1) (bound 1 1)
      (hf 1) (hg 1) (hcoef_bound.mono (fun x hx => hx 1 1)) (hcoef_sum 1 1)
    exact boundedHodgeEnergy_pos_of_finite_energy
      (f₀ 1) (g₀ 1) μ (h₀ 1) he.1 he.2 hreg

end ArithCoh.Parshin.PrymBoundaryAnalytic
