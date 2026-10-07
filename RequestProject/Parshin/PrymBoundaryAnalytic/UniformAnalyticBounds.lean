import RequestProject.Parshin.PrymBoundaryAnalytic.HodgeFamilyLimit

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Filter Topology MeasureTheory

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

def geometricEnergyMajorant (M r : ℝ) (n : ℕ) : ℝ := 2*M^2*(r^2)^n

theorem pairedCoefficients_norm_geometric_le (f F : ℕ → ℂ) (M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hf : ∀ n, ‖f n‖ ≤ M*r^n) (hF : ∀ n, ‖F n‖ ≤ M*r^n) (n : ℕ) :
    ‖pairedCoefficients f F n‖ ≤ M^2*(r^2)^n := by
  simp only [pairedCoefficients,norm_mul,Complex.norm_conj]
  calc
    _ ≤ (M*r^n)*(M*r^n) :=
      mul_le_mul (hf n) (hF n) (norm_nonneg _) (mul_nonneg hM (pow_nonneg hr _))
    _ = M^2*(r^2)^n := by simp [sq,mul_pow,mul_assoc,mul_left_comm,mul_comm]

/-- A common geometric coefficient bound controls both ends of each actual
Gram entry with one summable paired-energy majorant. -/
theorem two_ends_paired_geometric_le (f g F G : ℕ → ℂ) (M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hf : ∀ n, ‖f n‖ ≤ M*r^n) (hg : ∀ n, ‖g n‖ ≤ M*r^n)
    (hF : ∀ n, ‖F n‖ ≤ M*r^n) (hG : ∀ n, ‖G n‖ ≤ M*r^n) (n : ℕ) :
    ‖pairedCoefficients f F n‖ + ‖pairedCoefficients g G n‖ ≤
      geometricEnergyMajorant M r n := by
  have hp := pairedCoefficients_norm_geometric_le f F M r hM hr hf hF n
  have hn := pairedCoefficients_norm_geometric_le g G M r hM hr hg hG n
  unfold geometricEnergyMajorant
  linarith

theorem geometricEnergyMajorant_nonneg (M r : ℝ) (n : ℕ) :
    0 ≤ geometricEnergyMajorant M r n := by
  unfold geometricEnergyMajorant
  positivity

theorem geometricEnergyMajorant_summable (M r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (geometricEnergyMajorant M r) := by
  have hr₂ : r^2 < 1 := by nlinarith
  exact (summable_geometric_of_lt_one (sq_nonneg r) hr₂).mul_left (2*M^2)

/-- The energy-denominator summability is derived by comparison; it is not
introduced as an independent analytic hypothesis. -/
theorem geometricEnergyMajorant_weighted_summable (M r : ℝ)
    (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n => geometricEnergyMajorant M r n / (n+1)) := by
  apply (geometricEnergyMajorant_summable M r hr hr₁).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (div_nonneg (geometricEnergyMajorant_nonneg M r n) (by positivity))]
  exact div_le_self (geometricEnergyMajorant_nonneg M r n) (by norm_cast; omega)

theorem coefficients_norm_summable_of_uniform_geometric {X : Type*} {d : ℕ}
    (f : X → Fin d → ℕ → ℂ) (M r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hf : ∀ x i n, ‖f x i n‖ ≤ M*r^n) :
    ∀ x i, Summable (fun n => ‖f x i n‖) := by
  intro x i
  exact summable_norm_of_geometric_bound (f x i) M r hr hr₁ (hf x i)

/-- Uniform geometric coefficient bounds discharge both the per-parameter
absolute summability and the fixed paired-energy majorants. Actual collar
matrix convergence follows from the remaining coefficientwise limits. -/
theorem infiniteCollarRegularMatrix_family_geometric_tendsto {X : Type*} {l : Filter X} {d : ℕ}
    (ρ : X → ℝ) (c : X → Fin d → ℂ) (f g : X → Fin d → ℕ → ℂ)
    (f₀ g₀ : Fin d → ℕ → ℂ) (M r : ℝ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hf_bound : ∀ x i n, ‖f x i n‖ ≤ M*r^n)
    (hg_bound : ∀ x i n, ‖g x i n‖ ≤ M*r^n)
    (hf : ∀ i n, Tendsto (fun x => f x i n) l (𝓝 (f₀ i n)))
    (hg : ∀ i n, Tendsto (fun x => g x i n) l (𝓝 (g₀ i n))) :
    Tendsto (fun x => infiniteCollarRegularMatrix (ρ x) (c x) (f x) (g x)) l
      (𝓝 (collarRegularLimit f₀ g₀)) := by
  apply infiniteCollarRegularMatrix_family_tendsto ρ c f g f₀ g₀
    (fun _ _ => geometricEnergyMajorant M r) hρ hrange
    (coefficients_norm_summable_of_uniform_geometric f M r hr hr₁ hf_bound)
    (coefficients_norm_summable_of_uniform_geometric g M r hr hr₁ hg_bound) hf hg
  · exact Eventually.of_forall (fun x i j n =>
      two_ends_paired_geometric_le (f x i) (g x i) (f x j) (g x j) M r hM hr
        (hf_bound x i) (hg_bound x i) (hf_bound x j) (hg_bound x j) n)
  · exact fun _ _ => geometricEnergyMajorant_weighted_summable M r hr hr₁

/-- A normalized Hodge limit from actual varying collar and patch functions,
using a common geometric coefficient bound. No coefficient-sum, B-limit or
normalized Gram-limit assumption remains. -/
theorem collarPatchHodge_family_geometric_normalized_limit {X Z : Type*} [MeasurableSpace Z]
    {l : Filter X} [l.IsCountablyGenerated]
    (ρ : X → ℝ) (residue : ℂ) (f g : X → Fin 2 → ℕ → ℂ)
    (f₀ g₀ : Fin 2 → ℕ → ℂ) (M r : ℝ)
    (μ : Measure Z) [IsFiniteMeasure μ]
    (h : X → Fin 2 → Z → ℂ) (h₀ : Fin 2 → Z → ℂ) (P : ℝ)
    (hρ : Tendsto ρ l (𝓝[>] 0)) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hf_bound : ∀ x i n, ‖f x i n‖ ≤ M*r^n)
    (hg_bound : ∀ x i n, ‖g x i n‖ ≤ M*r^n)
    (hf : ∀ i n, Tendsto (fun x => f x i n) l (𝓝 (f₀ i n)))
    (hg : ∀ i n, Tendsto (fun x => g x i n) l (𝓝 (g₀ i n)))
    (hmeas : ∀ᶠ x in l, ∀ i, AEStronglyMeasurable (h x i) μ)
    (hpatch_bound : ∀ᶠ x in l, ∀ i, ∀ᵐ z ∂μ, ‖h x i z‖ ≤ P)
    (hpoint : ∀ i, ∀ᵐ z ∂μ, Tendsto (fun x => h x i z) l (𝓝 (h₀ i z))) :
    Tendsto (fun x =>
      PrymOneNodeMetric.hodgeScale (Real.sqrt (-Real.log (ρ x)))⁻¹ *
        collarPatchHodgeGram residue (f x) (g x) μ (h x) (ρ x) *
      PrymOneNodeMetric.hodgeScale (Real.sqrt (-Real.log (ρ x)))⁻¹) l
      (𝓝 (Matrix.diagonal ![(2*Real.pi*Complex.normSq residue : ℝ),
        (boundedHodgeEnergy (f₀ 1) (g₀ 1) μ (h₀ 1) : ℝ)])) := by
  apply collarPatchHodge_family_normalized_limit ρ residue f g f₀ g₀
    (fun _ _ => geometricEnergyMajorant M r) μ h h₀ P hρ
    (coefficients_norm_summable_of_uniform_geometric f M r hr hr₁ hf_bound)
    (coefficients_norm_summable_of_uniform_geometric g M r hr hr₁ hg_bound) hf hg
  · exact Eventually.of_forall (fun x i j n =>
      two_ends_paired_geometric_le (f x i) (g x i) (f x j) (g x j) M r hM hr
        (hf_bound x i) (hg_bound x i) (hf_bound x j) (hg_bound x j) n)
  · exact fun _ _ => geometricEnergyMajorant_weighted_summable M r hr hr₁
  · exact hmeas
  · exact hpatch_bound
  · exact hpoint

end ArithCoh.Parshin.PrymBoundaryAnalytic
