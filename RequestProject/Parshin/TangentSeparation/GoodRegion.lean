module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.TangentSeparation
open MeasureTheory

/-- Actual Markov/complement argument on any probability space.
The overlap expectation must be established from actual canonical isotropy. -/
theorem good_region_probability {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsProbabilityMeasure mu] (s : X → ℝ)
    (hs : Measurable s) (hi : Integrable s mu)
    (hn : ∀ x, 0 ≤ s x) (hmean : ∫ x, s x ∂mu = 2/3) :
    (1/3 : ℝ) ≤ mu.real {x | s x < 1} := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hn) hi 1
  rw [hmean, one_mul] at hm
  have hset : MeasurableSet {x | 1 ≤ s x} := hs measurableSet_Ici
  have hc := probReal_compl_eq_one_sub (μ := mu) hset
  have he : {x | 1 ≤ s x}ᶜ = {x | s x < 1} := by ext x; simp
  rw [he] at hc
  linarith

/-- The half-open good region contains the strict good region. -/
theorem closed_good_region_probability {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsProbabilityMeasure mu] (s : X → ℝ)
    (hs : Measurable s) (hi : Integrable s mu)
    (hn : ∀ x, 0 ≤ s x) (hmean : ∫ x, s x ∂mu = 2/3) :
    (1/3 : ℝ) ≤ mu.real {x | s x ≤ 1} := by
  apply le_trans (good_region_probability mu s hs hi hn hmean)
  exact measureReal_mono (fun x hx => show s x ≤ 1 from le_of_lt hx)

end ArithCoh.Parshin.TangentSeparation
