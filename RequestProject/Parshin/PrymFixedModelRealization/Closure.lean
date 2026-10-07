import RequestProject.Parshin.PrymFixedModelRealization.VerticalCartier
import RequestProject.Parshin.PrymDoubleConic.GlobalClosure

/-!
# Closing the fixed-pencil estimates from the constructed Cartier model

The input Cartier comparisons contain finite Weil coefficients and rational
generic-fibre units; their normal effectivity and the fixed comparison model
are derived in `VerticalCartier`. The uniform errors below are conclusions.

The literal multiplication index is `Hyp + 2 D₁`. This distinction matters:
substitution into Horikawa cancels the separating correction exactly.
Numerical arithmetic Noether, the geometric Petri/Hyp identity, and the
actual continuous Hodge/delta metrics remain named standard inputs.
-/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymFixedModelRealization

open PrymDoubleConic

/-- The actual Petri index includes twice the separating boundary. -/
def hyperellipticMass {E V F : Type*} [DecidableEq E]
    [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
    {M : FixedComparisonModel E V} {n : ℕ} (S : M.Specialization n F) : ℝ :=
  S.mass .petri - 2 * S.mass .separating

theorem hyperellipticMass_comparison {E V F : Type*} [DecidableEq E]
    [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
    {M : FixedComparisonModel E V} {n : ℕ} (S : M.Specialization n F)
    (hn : 12 ≤ n) :
    |hyperellipticMass S - Real.log (n : ℝ)| ≤
      M.errorConstant .petri + 2 * M.errorConstant .separating := by
  obtain ⟨hp₀, hp₁⟩ := abs_le.mp (S.petri_comparison hn)
  obtain ⟨hs₀, hs₁⟩ := abs_le.mp S.separating_comparison
  unfold hyperellipticMass
  apply abs_le.mpr
  constructor <;> linarith

/-- Substitution is made with the literal Petri index, rather than putting
it into a formula whose argument is the hyperelliptic contribution. -/
theorem literal_petri_horikawa_identity {W D D₀ D₁ I Hyp Phi : ℝ}
    (hSplit : D = D₀ + D₁) (hPetri : I = Hyp + 2 * D₁)
    (hHorikawa : W = (1/3 : ℝ) * D₀ + 3 * D₁ + (4/3 : ℝ) * Hyp + Phi) :
    W = (1/3 : ℝ) * D + (4/3 : ℝ) * I + Phi := by
  linarith

/-- The corrected literal-index formula needs no separate D₁ error. -/
theorem literal_petri_slope_error {W D I Phi L CD CI CPhi : ℝ}
    (hHorikawa : W = (1/3 : ℝ) * D + (4/3 : ℝ) * I + Phi)
    (hBoundary : |D - 26 * L| ≤ CD) (hPetri : |I - L| ≤ CI)
    (hPhi : |Phi| ≤ CPhi) :
    |W - (5/13 : ℝ) * D| ≤
      (2/39 : ℝ) * CD + (4/3 : ℝ) * CI + CPhi := by
  obtain ⟨hd₀, hd₁⟩ := abs_le.mp hBoundary
  obtain ⟨hi₀, hi₁⟩ := abs_le.mp hPetri
  obtain ⟨hf₀, hf₁⟩ := abs_le.mp hPhi
  apply abs_le.mpr
  constructor <;> linarith

theorem corrected_fixed_model_horikawa_closure
    {E V F : Type*} [DecidableEq E]
    [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
    (M : FixedComparisonModel E V)
    (Phi : InfinityTail → ℝ) (hPhi : Continuous Phi) :
    ∃ CS : ℝ, ∀ (n : ℕ) (hn : 12 ≤ n)
      (S : M.Specialization n F) (W D₀ Hyp : ℝ),
      S.mass .boundary = D₀ + S.mass .separating →
      S.mass .petri = Hyp + 2 * S.mass .separating →
      W = (1/3 : ℝ) * D₀ + 3 * S.mass .separating +
        (4/3 : ℝ) * Hyp + Phi (infinityParameter n hn) →
      |W - (5/13 : ℝ) * S.mass .boundary| ≤ CS := by
  obtain ⟨CPhi, hCPhi⟩ := Atlas.compact_remainder_bound hPhi
  refine ⟨(2/39 : ℝ) * (M.errorConstant .boundary + boundaryLogConstant) +
    (4/3 : ℝ) * M.errorConstant .petri + CPhi, ?_⟩
  intro n hn S W D₀ Hyp hSplit hPetri hHorikawa
  exact literal_petri_slope_error
    (literal_petri_horikawa_identity hSplit hPetri hHorikawa)
    (fixed_model_boundary_error n hn S) (S.petri_comparison hn)
    (hCPhi (infinityParameter n hn))

section ConstructedModel

variable {D H A K F : Type*} [AddCommGroup D] [PartialOrder D]
  [IsOrderedAddMonoid D] [Field K] [DecidableEq H]
  {C : NormalCartierAtlas D H A K} (R : FixedCartierComparisons C)

/-- The closure consumer is now instantiated by the model constructed
from the actual local-equation comparisons. No final comparison model,
uniform height/discriminant error, or desired slope is a producer field. -/
theorem constructed_cartier_noether_closure
    (norm delta : InfinityTail → ℝ) (hNorm : Continuous norm)
    (hPositive : ∀ r, 0 < norm r) (hDelta : Continuous delta)
    (constant : ℝ) :
    ∃ CH CD CW CS : ℝ, ∀ (n : ℕ) (hn : 12 ≤ n)
      (S : R.toFixedComparisonModel.Specialization n F) (W : ℝ),
      (12 * realizedHodgeHeight S norm hn = W + S.mass .boundary +
        delta (infinityParameter n hn) + constant) →
      |realizedHodgeHeight S norm hn - 3 * Real.log (n : ℝ)| ≤ CH ∧
      |S.mass .boundary - 26 * Real.log (n : ℝ)| ≤ CD ∧
      |W - 10 * Real.log (n : ℝ)| ≤ CW ∧
      |W - (5/13 : ℝ) * S.mass .boundary| ≤ CS ∧
      W ≤ (5/13 : ℝ) * S.mass .boundary + CS :=
  fixed_model_noether_closure norm delta hNorm hPositive hDelta constant

theorem constructed_cartier_noether_ratio_limit
    (norm delta : InfinityTail → ℝ) (hNorm : Continuous norm)
    (hPositive : ∀ r, 0 < norm r) (hDelta : Continuous delta)
    (constant : ℝ)
    (S : ∀ n : ℕ, R.toFixedComparisonModel.Specialization (n+12) F)
    (W : ℕ → ℝ)
    (hNoether : ∀ n, 12 * realizedHodgeHeight (S n) norm (by omega) =
      W n + (S n).mass .boundary +
        delta (infinityParameter (n+12) (by omega)) + constant) :
    Tendsto (fun n => W n / (S n).mass .boundary) atTop (𝓝 (5/13 : ℝ)) :=
  fixed_model_noether_ratio_limit norm delta hNorm hPositive hDelta constant S W hNoether

end ConstructedModel

end ArithCoh.Parshin.PrymFixedModelRealization
