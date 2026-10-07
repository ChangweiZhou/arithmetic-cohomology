import RequestProject.Parshin.PrymBoundaryAnalytic.InfiniteCollarFamily
import RequestProject.Parshin.PrymBoundaryAnalytic.InfiniteHodgeLimit

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexOrder BigOperators

namespace ArithCoh.Parshin.PrymBoundaryAnalytic
open PrymOneNodeMetric

/-- The conjugate-linear-first coefficient convention is the transpose of
the actual collar Gram convention. Its family limit is derived entrywise. -/
theorem infiniteCollarCoordinate_regular_family_tendsto {X : Type*} {l : Filter X} {d : ℕ}
    (ρ : X → ℝ) (c : X → Fin d → ℂ) (f g : X → Fin d → ℕ → ℂ)
    (f₀ g₀ : Fin d → ℕ → ℂ) (bound : Fin d → Fin d → ℕ → ℝ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1)
    (hf_sum : ∀ x i, Summable (fun n => ‖f x i n‖))
    (hg_sum : ∀ x i, Summable (fun n => ‖g x i n‖))
    (hf : ∀ i n, Tendsto (fun x => f x i n) l (𝓝 (f₀ i n)))
    (hg : ∀ i n, Tendsto (fun x => g x i n) l (𝓝 (g₀ i n)))
    (hbound : ∀ᶠ x in l, ∀ i j n,
      ‖pairedCoefficients (f x i) (f x j) n‖ +
        ‖pairedCoefficients (g x i) (g x j) n‖ ≤ bound i j n)
    (hsum : ∀ i j, Summable (fun n => bound i j n / (n+1))) :
    Tendsto (fun x => (infiniteCollarRegularMatrix (ρ x) (c x) (f x) (g x)).transpose) l
      (𝓝 (collarRegularLimit f₀ g₀).transpose) := by
  have ht := infiniteCollarRegularMatrix_family_tendsto ρ c f g f₀ g₀ bound
    hρ hrange hf_sum hg_sum hf hg hbound hsum
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (ht.apply_nhds j).apply_nhds i

/-- The actual collar-plus-patch regular remainder converges from raw
coefficient and patch-function inputs. This theorem supplies the B-limit
needed for normalization; it does not assume it. -/
theorem collarPatchHodge_family_remainder_tendsto {X Z : Type*} [MeasurableSpace Z]
    {l : Filter X} [l.IsCountablyGenerated]
    (ρ : X → ℝ) (r : ℂ) (f g : X → Fin 2 → ℕ → ℂ)
    (f₀ g₀ : Fin 2 → ℕ → ℂ) (bound : Fin 2 → Fin 2 → ℕ → ℝ)
    (μ : Measure Z) [IsFiniteMeasure μ]
    (h : X → Fin 2 → Z → ℂ) (h₀ : Fin 2 → Z → ℂ) (M : ℝ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1)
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
    (hpoint : ∀ i, ∀ᵐ z ∂μ, Tendsto (fun x => h x i z) l (𝓝 (h₀ i z))) :
    Tendsto (fun x => (infiniteCollarRegularMatrix (ρ x) ![r,0] (f x) (g x)).transpose +
      patchGram μ (h x)) l (𝓝 ((collarRegularLimit f₀ g₀).transpose + patchGram μ h₀)) := by
  exact (infiniteCollarCoordinate_regular_family_tendsto ρ (fun _ => ![r,0]) f g f₀ g₀ bound
    hρ hrange hf_sum hg_sum hf hg hcoef_bound hcoef_sum).add
    (patchGram_tendsto μ h h₀ M hmeas hpatch_bound hpoint)

/-- Normalized actual Gram convergence for parameter-varying Laurent
coefficients. The bounded diagonal is computed from limiting mode energies
and an actual patch integral. Neither a normalized Gram limit nor a B-limit
is a hypothesis. -/
theorem collarPatchHodge_family_normalized_limit {X Z : Type*} [MeasurableSpace Z]
    {l : Filter X} [l.IsCountablyGenerated]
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
    (hpoint : ∀ i, ∀ᵐ z ∂μ, Tendsto (fun x => h x i z) l (𝓝 (h₀ i z))) :
    Tendsto (fun x =>
      hodgeScale (Real.sqrt (-Real.log (ρ x)))⁻¹ *
        collarPatchHodgeGram r (f x) (g x) μ (h x) (ρ x) *
      hodgeScale (Real.sqrt (-Real.log (ρ x)))⁻¹) l
      (𝓝 (Matrix.diagonal ![(2*Real.pi*Complex.normSq r : ℝ),
        (boundedHodgeEnergy (f₀ 1) (g₀ 1) μ (h₀ 1) : ℝ)])) := by
  have hzero : Tendsto ρ l (𝓝 0) := hρ.mono_right nhdsWithin_le_nhds
  have hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1 := by
    have hpos := hρ.eventually self_mem_nhdsWithin
    have hsmall := hzero.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hpos,hsmall] with x hx hy
    exact ⟨hx,hy.le⟩
  have hB := collarPatchHodge_family_remainder_tendsto ρ r f g f₀ g₀ bound μ h h₀ M
    hzero hrange hf_sum hg_sum hf hg hcoef_bound hcoef_sum hmeas hpatch_bound hpoint
  have ht := residueGram_normalized_limit
    (fun x => Real.sqrt (-Real.log (ρ x))) (2*Real.pi*Complex.normSq r)
    (fun x => (infiniteCollarRegularMatrix (ρ x) ![r,0] (f x) (g x)).transpose + patchGram μ (h x))
    ((collarRegularLimit f₀ g₀).transpose + patchGram μ h₀)
    (log_neck_scale_tendsto ρ hρ) hB
  rw [boundedHodgeEnergy_identification] at ht
  apply ht.congr'
  filter_upwards [hrange] with x hx
  rw [collarPatchHodgeGram_eq_residueGram r (f x) (g x) μ (h x) (ρ x) hx.1 hx.2]

/-- The symmetric-square limit is consequently derived for the actual family
Gram matrices from the same raw analytic data. Its metric constant is computed. -/
theorem collarPatchHodge_family_square_gram_limit {X Z : Type*} [MeasurableSpace Z]
    {l : Filter X} [l.IsCountablyGenerated]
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
    (hpoint : ∀ i, ∀ᵐ z ∂μ, Tendsto (fun x => h x i z) l (𝓝 (h₀ i z))) :
    let κ := 2*Real.pi*Complex.normSq r
    let b := boundedHodgeEnergy (f₀ 1) (g₀ 1) μ (h₀ 1)
    Tendsto (fun x =>
      squareScale (Real.sqrt (-Real.log (ρ x)))⁻¹ *
        symmetricSquareGram (collarPatchHodgeGram r (f x) (g x) μ (h x) (ρ x)) *
      squareScale (Real.sqrt (-Real.log (ρ x)))⁻¹) l
      (𝓝 (Matrix.diagonal ![((κ^2 : ℝ) : ℂ),((κ*b/2 : ℝ) : ℂ),((b^2 : ℝ) : ℂ)])) := by
  dsimp only
  apply normalized_square_gram_limit
  exact collarPatchHodge_family_normalized_limit ρ r f g f₀ g₀ bound μ h h₀ M
    hρ hf_sum hg_sum hf hg hcoef_bound hcoef_sum hmeas hpatch_bound hpoint

end ArithCoh.Parshin.PrymBoundaryAnalytic
