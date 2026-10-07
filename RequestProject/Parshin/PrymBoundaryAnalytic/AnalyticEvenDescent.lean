module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
open Filter Topology
open scoped BigOperators ENNReal NNReal
namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- In one complex variable, the scalar coefficients determine the full
multilinear series. -/
theorem analyticSeries_eq_ofScalars (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    FormalMultilinearSeries.ofScalars ℂ p.coeff = p := by
  ext n
  simp only [FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn,
    FormalMultilinearSeries.apply_eq_prod_smul_coeff, smul_eq_mul]
  ring

/-- Actual evenness of the analytic germ forces the odd Taylor coefficients
to vanish, by uniqueness of its power-series expansion. -/
theorem analyticEven_odd_coeff_zero (f : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (hf : HasFPowerSeriesAt f p 0)
    (heven : ∀ᶠ w in 𝓝 (0 : ℂ), f (-w) = f w) (n : ℕ) :
    p.coeff (2*n+1) = 0 := by
  have hneg : HasFPowerSeriesAt (fun w : ℂ => f (-w))
      (p.compContinuousLinearMap (-ContinuousLinearMap.id ℂ ℂ)) 0 := by
    have hf' : HasFPowerSeriesAt f p ((-ContinuousLinearMap.id ℂ ℂ) 0) := by
      simpa using hf
    simpa using hf'.compContinuousLinearMap
      (u := -ContinuousLinearMap.id ℂ ℂ) (x := 0)
  have hseries := hneg.eq_formalMultilinearSeries_of_eventually hf heven
  rw [← analyticSeries_eq_ofScalars p,
    FormalMultilinearSeries.ofScalars_comp_neg_id] at hseries
  have hc := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff (2*n+1)) hseries
  simp only [FormalMultilinearSeries.coeff_ofScalars, pow_add, pow_mul,
    neg_one_sq, one_pow, pow_one, one_mul, neg_mul, one_mul] at hc
  have ht : (2 : ℂ)*p.coeff (2*n+1) = 0 := by linear_combination -hc
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

/-- The candidate descended series is constructed from the even coefficients;
no descended function or equality is supplied as a hypothesis. -/
def evenDescendedSeries (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => p.coeff (2*n))

theorem evenDescendedSeries_coeff (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    (evenDescendedSeries p).coeff n = p.coeff (2*n) := by
  simp [evenDescendedSeries]

/-- A positive radius for the original series produces a positive radius for
the constructed even-coefficient series. The bound transfers by `r^(2n)`. -/
theorem evenDescendedSeries_radius_pos (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : 0 < p.radius) : 0 < (evenDescendedSeries p).radius := by
  obtain ⟨r,hr0,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,_hC,hbound⟩ := p.norm_mul_pow_le_of_lt_radius hr
  have hq : ((r^2 : ℝ≥0) : ℝ≥0∞) ≤ (evenDescendedSeries p).radius := by
    apply (evenDescendedSeries p).le_radius_of_bound C
    intro n
    simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef,
      evenDescendedSeries_coeff, NNReal.coe_pow, pow_mul] using hbound (2*n)
  exact lt_of_lt_of_le (by
    simpa only [ENNReal.coe_pos] using pow_pos (ENNReal.coe_pos.mp hr0) 2) hq

theorem evenDescendedSeries_sum_zero (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : 0 < p.radius) : (evenDescendedSeries p).sum 0 = p.coeff 0 := by
  have hq := (evenDescendedSeries p).hasFPowerSeriesOnBall
    (evenDescendedSeries_radius_pos p hp)
  calc
    _ = (evenDescendedSeries p).coeff 0 := (hq.coeff_zero (fun _ => 1)).symm
    _ = p.coeff 0 := by simp only [evenDescendedSeries_coeff, mul_zero]

/-- Reindexing a convergent even series proves that its constructed descent
composed with squaring sums the original coefficient series. -/
theorem evenDescendedSeries_hasSum_square (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hodd : ∀ n : ℕ, p.coeff (2*n+1) = 0) (w : ℂ)
    (hw : w^2 ∈ Metric.eball 0 (evenDescendedSeries p).radius) :
    HasSum (fun n : ℕ => w^n*p.coeff n) ((evenDescendedSeries p).sum (w^2)) := by
  have heven : HasSum (fun n : ℕ => w^(2*n)*p.coeff (2*n))
      ((evenDescendedSeries p).sum (w^2)) := by
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      evenDescendedSeries_coeff, smul_eq_mul, ← pow_mul] using
      (evenDescendedSeries p).hasSum hw
  have hzero : HasSum (fun n : ℕ => w^(2*n+1)*p.coeff (2*n+1)) 0 := by
    simpa only [hodd, mul_zero] using (hasSum_zero (β := ℕ) (α := ℂ))
  simpa only [add_zero] using
    HasSum.even_add_odd (f := fun n : ℕ => w^n*p.coeff n) heven hzero

/-- A genuine even analytic germ descends through `w ↦ w²`. The analytic
function downstairs is constructed from its even Taylor coefficients. -/
theorem analyticEven_powerSeries_descent (f : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (hf : HasFPowerSeriesAt f p 0)
    (heven : ∀ᶠ w in 𝓝 (0 : ℂ), f (-w) = f w) :
    AnalyticAt ℂ (evenDescendedSeries p).sum 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), f w = (evenDescendedSeries p).sum (w^2) := by
  have hq := evenDescendedSeries_radius_pos p hf.radius_pos
  refine ⟨((evenDescendedSeries p).hasFPowerSeriesOnBall hq).analyticAt, ?_⟩
  have hball : ∀ᶠ w in 𝓝 (0 : ℂ),
      w^2 ∈ Metric.eball 0 (evenDescendedSeries p).radius := by
    have hsquare : Tendsto (fun w : ℂ => w^2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuousAt_id : ContinuousAt (fun w : ℂ => w) 0).pow 2).tendsto
    exact hsquare.eventually (Metric.eball_mem_nhds 0 hq)
  have hsum : ∀ᶠ w in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => w^n*p.coeff n) (f w) := by
    simpa only [zero_add, smul_eq_mul] using hasFPowerSeriesAt_iff.mp hf
  filter_upwards [hball,hsum] with w hw hs
  exact hs.unique (evenDescendedSeries_hasSum_square p
    (analyticEven_odd_coeff_zero f p hf heven) w hw)

theorem analyticEven_germ_descent (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (heven : ∀ᶠ w in 𝓝 (0 : ℂ), f (-w) = f w) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ), f w = φ (w^2) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨(evenDescendedSeries p).sum, analyticEven_powerSeries_descent f p hp heven⟩

/-- For a one-form coefficient `a(w) dw`, deck anti-invariance means
`a(-w)·(-1) = -a(w)`. It forces actual evenness and therefore descent. -/
theorem analyticAntiInvariantDifferential_germ_descent (a : ℂ → ℂ)
    (ha : AnalyticAt ℂ a 0)
    (hanti : ∀ᶠ w in 𝓝 (0 : ℂ), a (-w)*(-1) = -a w) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ), a w = φ (w^2) := by
  apply analyticEven_germ_descent a ha
  filter_upwards [hanti] with w hw
  simpa only [mul_neg_one, neg_inj] using hw

/-- Descent also preserves the value at the branch point, so a nonzero
upstairs coefficient gives a nonzero downstairs leading coefficient. -/
theorem analyticAntiInvariantDifferential_germ_descent_value (a : ℂ → ℂ)
    (ha : AnalyticAt ℂ a 0)
    (hanti : ∀ᶠ w in 𝓝 (0 : ℂ), a (-w)*(-1) = -a w) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = a 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), a w = φ (w^2) := by
  obtain ⟨p,hp⟩ := ha
  have heven : ∀ᶠ w in 𝓝 (0 : ℂ), a (-w) = a w := by
    filter_upwards [hanti] with w hw
    simpa only [mul_neg_one, neg_inj] using hw
  obtain ⟨hana,heq⟩ := analyticEven_powerSeries_descent a p hp heven
  refine ⟨(evenDescendedSeries p).sum,hana,?_,heq⟩
  exact (evenDescendedSeries_sum_zero p hp.radius_pos).trans (hp.coeff_zero (fun _ => 1))

end ArithCoh.Parshin.PrymBoundaryAnalytic
