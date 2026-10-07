import RequestProject.Parshin.PrymDoubleConic.Closing
import RequestProject.Parshin.PrymDoubleConic.CompactMetric

/-!
Complete fixed-family closure from a fixed Cartier comparison system,
continuous actual metrics on the compact infinity chart, and numerical
arithmetic Noether (or the independent Horikawa identity). The W and slope
bounds are conclusions. They are never geometric producer fields.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymDoubleConic

variable {E V : Type*} [DecidableEq E]
  [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
  {M : FixedComparisonModel E V} {F : Type*}

theorem boundaryValue_nonzero (n : ℕ) (hn : 12 ≤ n) : horizontalValue .boundary n ≠ 0 := by
  simpa [horizontalValue] using boundaryPolynomial_eval_ne_zero n hn

theorem fixed_model_boundary_error (n : ℕ) (hn : 12 ≤ n)
    (S : M.Specialization n F) :
    |S.mass .boundary - 26 * Real.log (n : ℝ)| ≤
      M.errorConstant .boundary + boundaryLogConstant :=
  discriminant_error_from_comparison n hn _ _
    (S.mass_comparison .boundary (boundaryValue_nonzero n hn))

/-- From a fixed model, one actual compact Hodge norm and continuous delta,
Noether gives the whole family's two-sided slope error. A final estimate on
height, discriminant, W or the slope is not an input. -/
theorem fixed_model_noether_closure
    (norm delta : InfinityTail → ℝ) (hNorm : Continuous norm)
    (hPositive : ∀ r, 0 < norm r) (hDelta : Continuous delta)
    (constant : ℝ) :
    ∃ CH CD CW CS : ℝ, ∀ (n : ℕ) (hn : 12 ≤ n)
      (S : M.Specialization n F) (W : ℝ),
      (12 * realizedHodgeHeight S norm hn = W + S.mass .boundary +
        delta (infinityParameter n hn) + constant) →
      |realizedHodgeHeight S norm hn - 3 * Real.log (n : ℝ)| ≤ CH ∧
      |S.mass .boundary - 26 * Real.log (n : ℝ)| ≤ CD ∧
      |W - 10 * Real.log (n : ℝ)| ≤ CW ∧
      |W - (5/13 : ℝ) * S.mass .boundary| ≤ CS ∧
      W ≤ (5/13 : ℝ) * S.mass .boundary + CS := by
  obtain ⟨CN, hCN⟩ := compact_log_norm_bound hNorm hPositive
  obtain ⟨Cdelta, hCdelta⟩ := compact_delta_bound hDelta
  let CH := M.errorConstant .hodge + CN
  let CD := M.errorConstant .boundary + boundaryLogConstant
  let CW := 12*CH + CD + Cdelta + |constant|
  let CS := 12*CH + (18/13 : ℝ)*CD + Cdelta + |constant|
  refine ⟨CH, CD, CW, CS, ?_⟩
  intro n hn S W hNoether
  have hh := realizedHodgeHeight_error S hn norm CN hCN
  have hd := fixed_model_boundary_error n hn S
  have hw := noether_fixed_family_error hNoether hh hd (hCdelta (infinityParameter n hn))
  have hs := noether_slope_error hNoether hh hd (hCdelta (infinityParameter n hn))
  refine ⟨hh, hd, hw, hs, ?_⟩
  have hUpper : W - (5/13 : ℝ) * S.mass .boundary ≤ CS := (abs_le.mp hs).2
  linarith only [hUpper]

/-- The sharp limiting slope on the actual chosen specialization family
follows from the fixed-model and compact-metric closure. Uniform errors
are derived inside the proof, rather than supplied as extra hypotheses. -/
theorem fixed_model_noether_ratio_limit
    (norm delta : InfinityTail → ℝ) (hNorm : Continuous norm)
    (hPositive : ∀ r, 0 < norm r) (hDelta : Continuous delta)
    (constant : ℝ)
    (S : ∀ n : ℕ, M.Specialization (n+12) F) (W : ℕ → ℝ)
    (hNoether : ∀ n, 12 * realizedHodgeHeight (S n) norm (by omega) =
      W n + (S n).mass .boundary +
        delta (infinityParameter (n+12) (by omega)) + constant) :
    Tendsto (fun n => W n / (S n).mass .boundary) atTop (𝓝 (5/13 : ℝ)) := by
  obtain ⟨CH, CD, CW, CS, h⟩ :=
    fixed_model_noether_closure (M := M) (F := F)
      norm delta hNorm hPositive hDelta constant
  apply fixed_family_shifted_ratio_limit (CW := CW) (CD := CD)
  · intro n
    exact (h (n+12) (by omega) (S n) (W n) (hNoether n)).2.2.1
  · intro n
    exact (h (n+12) (by omega) (S n) (W n) (hNoether n)).2.1

/-- Independent Horikawa closure from the same fixed-model Petri section and
purely vertical separating discrepancy, with continuous compact remainder. -/
theorem fixed_model_horikawa_closure
    (Phi : InfinityTail → ℝ) (hPhi : Continuous Phi) :
    ∃ CS : ℝ, ∀ (n : ℕ) (hn : 12 ≤ n)
      (S : M.Specialization n F) (W D₀ : ℝ),
      (S.mass .boundary = D₀ + S.mass .separating) →
      0 ≤ S.mass .separating →
      (W = (1/3 : ℝ)*D₀ + 3*S.mass .separating +
        (4/3 : ℝ)*S.mass .petri + Phi (infinityParameter n hn)) →
      |W - (5/13 : ℝ)*S.mass .boundary| ≤ CS := by
  obtain ⟨CPhi, hCPhi⟩ := Atlas.compact_remainder_bound hPhi
  refine ⟨(2/39 : ℝ)*(M.errorConstant .boundary + boundaryLogConstant) +
    (8/3 : ℝ)*M.errorConstant .separating +
    (4/3 : ℝ)*M.errorConstant .petri + CPhi, ?_⟩
  intro n hn S W D₀ hSplit hNonnegative hHorikawa
  exact horikawa_slope_error hHorikawa hSplit (fixed_model_boundary_error n hn S)
    hNonnegative ((le_abs_self _).trans S.separating_comparison)
    (S.petri_comparison hn) (hCPhi (infinityParameter n hn))

end ArithCoh.Parshin.PrymDoubleConic
