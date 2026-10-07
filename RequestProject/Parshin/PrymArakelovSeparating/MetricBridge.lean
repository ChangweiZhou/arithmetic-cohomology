import RequestProject.Parshin.PrymArakelovSeparating.PatchBounds
import RequestProject.Parshin.PrymArakelovSeparating.SourceExpansion
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ComplexOrder MatrixOrder
namespace ArithCoh.Parshin.PrymArakelovSeparating

/-- A two-sided form bound on the actual normalized Gram produces its log
norm expansion. No normalized Gram limit or determinant bound is assumed. -/
theorem exponential_gram_logExpansion {X ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter X} (L : X → ℝ) (rate : ι → ℝ) (H : X → Matrix ι ι ℂ)
    (c C : ℝ) (hc : 0<c) (hC : 0<C)
    (hH : ∀ᶠ x in l, (H x).IsHermitian ∧ scalarGram c ≤ H x ∧ H x ≤ scalarGram C) :
    LogExpansion l L (fun x => Real.log (PrymSeparating.gramDeterminantNorm
      (exponentialGram rate (L x) (H x)))) (∑ i, rate i) 0 := by
  let a : ℝ := (Fintype.card ι:ℝ)/2*Real.log c
  let b : ℝ := (Fintype.card ι:ℝ)/2*Real.log C
  refine ⟨|a|+|b|,by positivity,?_⟩
  filter_upwards [hH] with x hx
  have hd := gram_determinant_sandwich hx.1 (le_of_lt hc) hx.2.1 hx.2.2
  have hp : 0<(H x).det.re := lt_of_lt_of_le (pow_pos hc _) hd.1
  have hp' : 0<(exponentialGram rate (L x) (H x)).det.re := by
    rw [exponential_gram_det]
    positivity
  have hb := exponential_gram_log_bounds rate (L x) hx.1 hc hC hx.2.1 hx.2.2
  unfold PrymSeparating.gramDeterminantNorm
  rw [Real.log_sqrt (le_of_lt hp')]
  simp only [zero_mul,sub_zero,Real.norm_eq_abs]
  apply abs_le.mpr
  change a≤_ ∧ _≤b at hb
  constructor
  · linarith [neg_abs_le a,abs_nonneg b]
  · linarith [le_abs_self b,abs_nonneg a]

theorem separating_arakelov_target_logExpansion {X : Type*} {l : Filter X}
    (L : X → ℝ) (H : X → Matrix (Fin 6) (Fin 6) ℂ)
    (c C : ℝ) (hc : 0<c) (hC : 0<C)
    (hH : ∀ᶠ x in l, (H x).IsHermitian ∧ scalarGram c ≤ H x ∧ H x ≤ scalarGram C) :
    LogExpansion l L (fun x => Real.log (PrymSeparating.gramDeterminantNorm
      (exponentialGram separatingArakelovRates (L x) (H x)))) (4/3) 0 := by
  simpa only [separating_arakelov_rate_sum] using
    exponential_gram_logExpansion L separatingArakelovRates H c C hc hC hH

/-- The target log expansion is produced from actual bounded patch
sections, their central independence, domination by the full metric, and
normalized diagonal energy bounds. A final Gram sandwich is not an input. -/
theorem separating_target_from_patch_sections {X Z : Type*} [MeasurableSpace Z]
    {l : Filter X} [l.IsCountablyGenerated] {k : ℕ}
    (L : X → ℝ) (H : X → Matrix (Fin 6) (Fin 6) ℂ) (B : ℝ)
    (μ : Fin k → MeasureTheory.Measure Z)
    (hfinite : ∀ a, MeasureTheory.IsFiniteMeasure (μ a))
    (f : X → Fin k → Fin 6 → Z → ℂ) (f₀ : Fin k → Fin 6 → Z → ℂ) (M : Fin k → ℝ)
    (hmeas : ∀ a, ∀ᶠ x in l, ∀ i, MeasureTheory.AEStronglyMeasurable (f x a i) (μ a))
    (hbound : ∀ a, ∀ᶠ x in l, ∀ i, ∀ᵐ z ∂μ a, ‖f x a i z‖ ≤ M a)
    (hpoint : ∀ a i, ∀ᵐ z ∂μ a, Tendsto (fun x => f x a i z) l (𝓝 (f₀ a i z)))
    (hindependent : (PrymBoundaryAnalytic.finitePatchGram μ f₀).PosDef)
    (hpsd : ∀ᶠ x in l, (H x).PosSemidef)
    (hdiag : ∀ᶠ x in l, ∀ i, (H x i i).re ≤ B)
    (hdom : ∀ᶠ x in l, PrymBoundaryAnalytic.finitePatchGram μ (f x) ≤ H x) :
    LogExpansion l L (fun x => Real.log (PrymSeparating.gramDeterminantNorm
      (exponentialGram separatingArakelovRates (L x) (H x)))) (4/3) 0 := by
  obtain ⟨c,hc,hl⟩ := finite_patch_sections_lower μ hfinite f f₀ M hmeas hbound hpoint hindependent
  have hC : 0 < (6:ℝ)*max B 1 := by
    have : (0:ℝ)<max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  apply separating_arakelov_target_logExpansion L H c (6*max B 1) hc hC
  filter_upwards [hl,hpsd,hdiag,hdom] with x hx hp hd hdomx
  refine ⟨hp.1,le_trans hx hdomx,?_⟩
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    gram_diagonal_upper hp (fun i => le_trans (hd i) (le_max_left B 1))

/-- Connected metric consumer: the source expansion follows from actual
Gram congruence and a positive normalized limit; the prescribed target
expansion follows from a two-sided form estimate. The local budget tends to
minus infinity. Neither expansion nor budget sign is an input field.
Geometric identification of the supplied Grams remains a separate producer. -/
theorem separating_arakelov_budget_from_grams {X : Type*} {l : Filter X}
    (L : X → ℝ) (hL : Tendsto L l atTop)
    (E : X → Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ)
    (E₀ : Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ)
    (hE : Tendsto E l (𝓝 E₀)) (hpositive : 0<E₀.det.re)
    (H : X → Matrix (Fin 6) (Fin 6) ℂ) (c C : ℝ) (hc : 0<c) (hC : 0<C)
    (hH : ∀ᶠ x in l, (H x).IsHermitian ∧ scalarGram c ≤ H x ∧ H x ≤ scalarGram C) :
    Tendsto (fun x => directBudget 63
      (Real.log (PrymSeparating.gramDeterminantNorm
        (PrymSeparating.gradedGram 99 45 45 (Real.sqrt (L x):ℂ) (E x))))
      (Real.log (PrymSeparating.gramDeterminantNorm
        (exponentialGram separatingArakelovRates (L x) (H x))))) l atBot := by
  exact separating_budget_tendsto_atBot hL
    (separating_source_log_expansion L hL E E₀ hE hpositive)
    (separating_arakelov_target_logExpansion L H c C hc hC hH)

end ArithCoh.Parshin.PrymArakelovSeparating
