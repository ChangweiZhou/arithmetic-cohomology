import RequestProject.Parshin.PrymDoubleConic.AllPlace
import RequestProject.Parshin.Atlas.Inputs

/-!
The common infinity section in the O(3) Hodge frame. A continuous positive
norm is the standard actual Hodge-metric realization on the compact smooth
infinity chart. The same section supplies the finite normalized mass; no
independent favorable local frames or desired height estimate is supplied.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymDoubleConic

def InfinityTail := {r : ℝ // r ∈ Set.Icc (0 : ℝ) (1/12 : ℝ)}

instance : Nonempty InfinityTail := ⟨⟨0, by norm_num⟩⟩
instance : TopologicalSpace InfinityTail :=
  inferInstanceAs (TopologicalSpace (Set.Icc (0 : ℝ) (1/12 : ℝ)))
instance : CompactSpace InfinityTail := inferInstanceAs (CompactSpace (Set.Icc (0 : ℝ) (1/12 : ℝ)))

def infinityParameter (n : ℕ) (hn : 12 ≤ n) : InfinityTail :=
  ⟨(n : ℝ)⁻¹, by
    have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · positivity
    · simpa only [one_div] using
        (inv_le_inv₀ (by linarith : (0 : ℝ) < n) (by norm_num : (0 : ℝ) < 12)).2 hnR⟩

theorem compact_log_norm_bound {norm : InfinityTail → ℝ}
    (hNorm : Continuous norm) (hPositive : ∀ r, 0 < norm r) :
    ∃ C : ℝ, ∀ r, |Real.log (norm r)| ≤ C :=
  Atlas.compact_remainder_bound (hNorm.log (fun r => (hPositive r).ne'))

theorem compact_delta_bound {delta : InfinityTail → ℝ}
    (hDelta : Continuous delta) : ∃ C : ℝ, ∀ r, |delta r| ≤ C :=
  Atlas.compact_remainder_bound hDelta

variable {E V : Type*} [DecidableEq E]
  [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
  {M : FixedComparisonModel E V} {n : ℕ} {F : Type*}

/-- Degree of the fixed Hodge infinity section, normalized by the extension
field degree already used in the finite mass. The Hodge norm is evaluated
on that same section and at that same parameter. -/
def realizedHodgeHeight (S : M.Specialization n F)
    (norm : InfinityTail → ℝ) (hn : 12 ≤ n) : ℝ :=
  S.mass .hodge - Real.log (norm (infinityParameter n hn))

theorem realizedHodgeHeight_error (S : M.Specialization n F) (hn : 12 ≤ n)
    (norm : InfinityTail → ℝ) (C : ℝ)
    (hNorm : ∀ r, |Real.log (norm r)| ≤ C) :
    |realizedHodgeHeight S norm hn - 3 * Real.log (n : ℝ)| ≤
      M.errorConstant .hodge + C := by
  have hFinite := S.hodge_comparison hn
  have hArch := hNorm (infinityParameter n hn)
  unfold realizedHodgeHeight
  obtain ⟨hflo, hfhi⟩ := abs_le.mp hFinite
  obtain ⟨halo, hahi⟩ := abs_le.mp hArch
  apply abs_le.mpr
  constructor <;> linarith

/-- Uniformity follows from the fixed model and compact norm, rather than
from an n-dependent height error field. -/
theorem realizedHodgeHeight_uniform {norm : InfinityTail → ℝ}
    (hNorm : Continuous norm) (hPositive : ∀ r, 0 < norm r) :
    ∃ C : ℝ, ∀ (n : ℕ) (hn : 12 ≤ n) (S : M.Specialization n F),
      |realizedHodgeHeight S norm hn - 3 * Real.log (n : ℝ)| ≤ C := by
  obtain ⟨CN, hCN⟩ := compact_log_norm_bound hNorm hPositive
  refine ⟨M.errorConstant .hodge + CN, ?_⟩
  intro n hn S
  exact realizedHodgeHeight_error S hn norm CN hCN

end ArithCoh.Parshin.PrymDoubleConic
