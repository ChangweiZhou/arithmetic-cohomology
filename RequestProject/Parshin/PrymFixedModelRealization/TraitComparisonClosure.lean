import RequestProject.Parshin.PrymFixedModelRealization.TraitComparison
import RequestProject.Parshin.PrymFixedModelRealization.Closure

/-!
Compose the actual-section Dedekind trait producer with the constructed
vertical Cartier model and the frozen compact-tail arithmetic consumers.
Final bounds are conclusions.  Arithmetic Noether and the actual continuous
Hodge and delta metrics are retained standard realization inputs.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymFixedModelRealization

open PrymDoubleConic IsDedekindDomain

variable {D H A G R K F : Type*} [AddCommGroup D] [PartialOrder D]
  [IsOrderedAddMonoid D] [Field G] [DecidableEq H]
  [CommRing R] [IsDedekindDomain R] [Field K] [CharZero K]
  [Algebra R K] [IsFractionRing R K]
  {C : NormalCartierAtlas D H A G} (Q : FixedCartierComparisons C)

/-- Neither the old final comparison model nor its final local arithmetic
identity is assumed: both are constructed before applying Noether. -/
theorem actual_section_noether_closure
    (norm delta : InfinityTail → ℝ) (hNorm : Continuous norm)
    (hPositive : ∀ r, 0 < norm r) (hDelta : Continuous delta)
    (constant : ℝ) :
    ∃ CH CD CW CS : ℝ, ∀ (n : ℕ) (hn : 12 ≤ n)
      (T : TraitSectionRealization (F := F) (R := R) (K := K)
        Q.toFixedComparisonModel n hn) (W : ℝ),
      (12 * realizedHodgeHeight T.toSpecialization norm hn =
        W + T.toSpecialization.mass .boundary +
          delta (infinityParameter n hn) + constant) →
      |realizedHodgeHeight T.toSpecialization norm hn - 3 * Real.log (n : ℝ)| ≤ CH ∧
      |T.toSpecialization.mass .boundary - 26 * Real.log (n : ℝ)| ≤ CD ∧
      |W - 10 * Real.log (n : ℝ)| ≤ CW ∧
      |W - (5/13 : ℝ) * T.toSpecialization.mass .boundary| ≤ CS ∧
      W ≤ (5/13 : ℝ) * T.toSpecialization.mass .boundary + CS := by
  obtain ⟨CH, CD, CW, CS, h⟩ :=
    constructed_cartier_noether_closure (F := F) Q
      norm delta hNorm hPositive hDelta constant
  exact ⟨CH, CD, CW, CS, fun n hn T W hNoether =>
    h n hn T.toSpecialization W hNoether⟩

/-- Limiting slope of the integer tail, from actual common sections and
extension-normalized trait orders. -/
theorem actual_section_noether_ratio_limit
    (norm delta : InfinityTail → ℝ) (hNorm : Continuous norm)
    (hPositive : ∀ r, 0 < norm r) (hDelta : Continuous delta)
    (constant : ℝ)
    (T : ∀ n : ℕ, TraitSectionRealization (F := F) (R := R) (K := K)
      Q.toFixedComparisonModel (n + 12) (by omega))
    (W : ℕ → ℝ)
    (hNoether : ∀ n, 12 * realizedHodgeHeight (T n).toSpecialization norm (by omega) =
      W n + (T n).toSpecialization.mass .boundary +
        delta (infinityParameter (n + 12) (by omega)) + constant) :
    Tendsto (fun n => W n / (T n).toSpecialization.mass .boundary)
      atTop (𝓝 (5/13 : ℝ)) :=
  constructed_cartier_noether_ratio_limit Q norm delta hNorm hPositive hDelta
    constant (fun n => (T n).toSpecialization) W hNoether

/-- The independent Horikawa route uses the literal Petri section with its
actual separating correction, rather than silently substituting it for Hyp. -/
theorem actual_section_horikawa_closure
    (Phi : InfinityTail → ℝ) (hPhi : Continuous Phi) :
    ∃ CS : ℝ, ∀ (n : ℕ) (hn : 12 ≤ n)
      (T : TraitSectionRealization (F := F) (R := R) (K := K)
        Q.toFixedComparisonModel n hn) (W D₀ Hyp : ℝ),
      T.toSpecialization.mass .boundary = D₀ + T.toSpecialization.mass .separating →
      T.toSpecialization.mass .petri = Hyp + 2 * T.toSpecialization.mass .separating →
      W = (1/3 : ℝ) * D₀ + 3 * T.toSpecialization.mass .separating +
        (4/3 : ℝ) * Hyp + Phi (infinityParameter n hn) →
      |W - (5/13 : ℝ) * T.toSpecialization.mass .boundary| ≤ CS := by
  obtain ⟨CS, h⟩ := corrected_fixed_model_horikawa_closure
    (F := F) Q.toFixedComparisonModel Phi hPhi
  exact ⟨CS, fun n hn T W D₀ Hyp hSplit hPetri hHorikawa =>
    h n hn T.toSpecialization W D₀ Hyp hSplit hPetri hHorikawa⟩

end ArithCoh.Parshin.PrymFixedModelRealization
