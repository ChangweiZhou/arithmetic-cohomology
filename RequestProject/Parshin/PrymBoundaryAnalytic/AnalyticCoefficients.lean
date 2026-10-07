module
public import RequestProject.Parshin.PrymBoundaryAnalytic.PairingSeries
public import Mathlib.Analysis.Analytic.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Topology
open scoped ENNReal NNReal
namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- Positive-mode coefficients of an actual complex analytic power series.
The zero mode is omitted and handled by the residue integral. -/
def analyticTailCoefficients (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) : ℂ :=
  p (n+1) (fun _ => 1)

/-- A radius larger than the outer circle proves exponential coefficient
bounds; no coefficient-majorant hypothesis is inserted here. -/
theorem analyticTail_geometric_bound (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : (1 : ℝ≥0∞) < p.radius) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ r < 1 ∧
      ∀ n, ‖analyticTailCoefficients p n‖ ≤ M*r^n := by
  obtain ⟨r,hr,M,hM,hbound⟩ := p.norm_mul_pow_le_mul_pow_of_lt_radius (r := 1) hp
  refine ⟨M,r,hM,hr.1,hr.2,?_⟩
  intro n
  have hcoeff : ‖analyticTailCoefficients p n‖ ≤ ‖p (n+1)‖ := by
    simp [analyticTailCoefficients]
  have hn : ‖p (n+1)‖ ≤ M*r^(n+1) := by
    have hn := hbound (n+1)
    simp only [NNReal.coe_one,one_pow,mul_one] at hn
    exact hn
  calc
    _ ≤ ‖p (n+1)‖ := hcoeff
    _ ≤ M*r^(n+1) := hn
    _ ≤ M*r^n := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2.le) hM.le

theorem analyticTail_finiteRegularEnergy (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : (1 : ℝ≥0∞) < p.radius) : finiteRegularEnergy (analyticTailCoefficients p) := by
  obtain ⟨M,r,hM,hr,hr₁,hbound⟩ := analyticTail_geometric_bound p hp
  exact finiteRegularEnergy_of_geometric_bound _ M r hM.le hr.le hr₁ hbound

/-- Actual HasFPowerSeriesOnBall data, rather than a quoted plumbing theorem,
provide the regular energy convergence criterion. -/
theorem hasFPowerSeriesOnBall_finiteRegularEnergy
    (f : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ) (z : ℂ) (R : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p z R) (hR : 1 < R) :
    finiteRegularEnergy (analyticTailCoefficients p) :=
  analyticTail_finiteRegularEnergy p (hR.trans_le hf.r_le)

/-- Hence the regular annular pairing converges for genuine analytic series
extending beyond the outer circle, with its summability derived internally. -/
theorem analytic_regular_pairing_tendsto {X : Type*} {l : Filter X}
    (ρ : X → ℝ) (p q : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : (1 : ℝ≥0∞) < p.radius) (hq : (1 : ℝ≥0∞) < q.radius)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 ≤ ρ x ∧ ρ x ≤ 1) :
    Tendsto (fun x => regularEnergy (ρ x)
      (pairedCoefficients (analyticTailCoefficients p) (analyticTailCoefficients q))) l
      (𝓝 (∑' n : ℕ, (1/(n+1) : ℝ)*
        pairedCoefficients (analyticTailCoefficients p) (analyticTailCoefficients q) n)) :=
  regular_pairing_tendsto ρ _ _ hρ hrange
    (analyticTail_finiteRegularEnergy p hp) (analyticTail_finiteRegularEnergy q hq)

end ArithCoh.Parshin.PrymBoundaryAnalytic
