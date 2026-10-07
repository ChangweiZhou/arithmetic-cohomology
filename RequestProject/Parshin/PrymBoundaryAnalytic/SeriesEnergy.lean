module
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- The radial integral factor of the positive Fourier mode `n+1` on
an annulus with inner radius `ρ`. The factor π is kept outside. -/
def radialWeight (ρ : ℝ) (n : ℕ) : ℝ :=
  (1 - ρ ^ (2 * (n+1))) / (n+1)

theorem radialWeight_nonneg (ρ : ℝ) (n : ℕ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    0 ≤ radialWeight ρ n := by
  unfold radialWeight
  apply div_nonneg
  · exact sub_nonneg.mpr (pow_le_one₀ hρ hρ₁)
  · positivity

theorem radialWeight_le (ρ : ℝ) (n : ℕ) : radialWeight ρ n ≤ 1 / (n+1) := by
  unfold radialWeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp : 0 ≤ ρ ^ (2 * (n+1)) := by
    rw [Nat.mul_comm 2 (n+1),pow_mul]
    exact sq_nonneg (ρ^(n+1))
  linarith

theorem radialWeight_tendsto {X : Type*} {l : Filter X}
    (ρ : X → ℝ) (hρ : Tendsto ρ l (𝓝 0)) (n : ℕ) :
    Tendsto (fun x => radialWeight (ρ x) n) l (𝓝 (1/(n+1))) := by
  have he : 2 * (n+1) ≠ 0 := by omega
  simpa [radialWeight,zero_pow he] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hρ.pow (2*(n+1)))).div_const (n+1 : ℝ)

/-- Infinite coefficient pairing arising after angular orthogonality. -/
def regularEnergy (ρ : ℝ) (c : ℕ → ℂ) : ℂ :=
  ∑' n, (radialWeight ρ n : ℂ) * c n

theorem regularEnergy_summable (ρ : ℝ) (c : ℕ → ℂ)
    (hc : Summable (fun n => ‖c n‖ / (n+1)))
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    Summable (fun n => (radialWeight ρ n : ℂ) * c n) := by
  apply hc.of_norm_bounded
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (radialWeight_nonneg ρ n hρ hρ₁)]
  calc
    _ ≤ (1/(n+1)) * ‖c n‖ :=
      mul_le_mul_of_nonneg_right (radialWeight_le ρ n) (norm_nonneg _)
    _ = _ := by ring

/-- Continuity at the pinched annulus is proved by dominated convergence of
an infinite series; it is not supplied as a Faltings/plumbing hypothesis. -/
theorem regularEnergy_tendsto {X : Type*} {l : Filter X}
    (ρ : X → ℝ) (c : ℕ → ℂ)
    (hρ : Tendsto ρ l (𝓝 0)) (hρrange : ∀ᶠ x in l, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hc : Summable (fun n => ‖c n‖ / (n+1))) :
    Tendsto (fun x => regularEnergy (ρ x) c) l
      (𝓝 (∑' n : ℕ, (1/(n+1) : ℝ) * c n)) := by
  apply tendsto_tsum_of_dominated_convergence hc
  · intro n
    exact (radialWeight_tendsto ρ hρ n).ofReal.mul_const (c n)
  · filter_upwards [hρrange] with x hx n
    rw [norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (radialWeight_nonneg (ρ x) n hx.1 hx.2)]
    calc
      _ ≤ (1/(n+1)) * ‖c n‖ :=
        mul_le_mul_of_nonneg_right (radialWeight_le (ρ x) n) (norm_nonneg _)
      _ = _ := by ring

/-- A varying coefficient family is allowed, with a summable local majorant.
The conclusion is derived rather than assumed coefficientwise in the sum. -/
theorem regularEnergy_family_tendsto {X : Type*} {l : Filter X}
    (ρ : X → ℝ) (c : X → ℕ → ℂ) (c₀ : ℕ → ℂ) (bound : ℕ → ℝ)
    (hρ : Tendsto ρ l (𝓝 0)) (hρrange : ∀ᶠ x in l, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hc : ∀ n, Tendsto (fun x => c x n) l (𝓝 (c₀ n)))
    (hbound : ∀ᶠ x in l, ∀ n, ‖c x n‖ ≤ bound n)
    (hsum : Summable (fun n => bound n / (n+1))) :
    Tendsto (fun x => regularEnergy (ρ x) (c x)) l
      (𝓝 (∑' n : ℕ, (1/(n+1) : ℝ) * c₀ n)) := by
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro n
    exact (radialWeight_tendsto ρ hρ n).ofReal.mul (hc n)
  · filter_upwards [hρrange,hbound] with x hx hb n
    rw [norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (radialWeight_nonneg (ρ x) n hx.1 hx.2)]
    calc
      _ ≤ (1/(n+1)) * ‖c x n‖ :=
        mul_le_mul_of_nonneg_right (radialWeight_le (ρ x) n) (norm_nonneg _)
      _ ≤ (1/(n+1)) * bound n := mul_le_mul_of_nonneg_left (hb n) (by positivity)
      _ = _ := by ring

end ArithCoh.Parshin.PrymBoundaryAnalytic
