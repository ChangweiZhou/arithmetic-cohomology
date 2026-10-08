import RequestProject.Parshin.PrymDoubleConicPell.Boundary
import RequestProject.Parshin.PrymFixedModelRealization.CompactRational

/-!
Unconditional producers for the two extremal proximity rates. These use
the actual frozen degree-26 section, Euclidean representative height and
primitive Pell/integer coordinates. No curve invariant, metric comparison
or Diophantine approximation theorem is an input.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymRothSlope
open PrymDoubleConicPell PrymFixedModelRealization

def pellHeight (n : ℕ) : ℝ :=
  fubiniStudyHeight ((pell n).2:ℝ) ((pell n).1:ℝ)

def pellSectionProximity (n : ℕ) : ℝ :=
  26*pellHeight n-Real.log |(boundaryCoordinate n:ℝ)|

theorem pell_height_log_error (n : ℕ) :
    0 ≤ pellHeight n-Real.log (denominator n) ∧
      pellHeight n-Real.log (denominator n) ≤ Real.log 2/2 := by
  have hp := pell_positive n
  have hv : (0:ℝ) < (pell n).1 := by exact_mod_cast hp.1
  have hu : (0:ℝ) ≤ (pell n).2 := by exact_mod_cast hp.2
  have hn : ((pell n).1:ℝ)^2-2*((pell n).2:ℝ)^2=1 := by
    exact_mod_cast pell_norm n
  have huv : ((pell n).2:ℝ) ≤ (pell n).1 := by nlinarith
  have h := fubiniStudyHeight_maximum_error
    (Or.inr hv.ne' : ((pell n).2:ℝ) ≠ 0 ∨ ((pell n).1:ℝ) ≠ 0)
  simpa [pellHeight,maximumHeight,denominator,abs_of_nonneg hu,
    abs_of_pos hv,max_eq_right huv] using h

theorem pellHeight_atTop : Tendsto pellHeight atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) denominator_log_atTop
  linarith [(pell_height_log_error n).1]

theorem pell_proximity_error (n : ℕ) :
    |pellSectionProximity n-2*pellHeight n| ≤
      12*Real.log 2+boundaryErrorConstant := by
  obtain ⟨hhl,hhu⟩ := pell_height_log_error n
  obtain ⟨hbl,hbu⟩ := abs_le.mp (PrymDoubleConicPell.boundary_log_error n)
  have hlog : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  unfold pellSectionProximity
  apply abs_le.mpr
  constructor <;> linarith

theorem pell_proximity_rate :
    Tendsto (fun n => pellSectionProximity n/pellHeight n) atTop (𝓝 (2:ℝ)) :=
  Transition.bounded_scaled_limit pellHeight_atTop pell_proximity_error

def integerHeight (n : ℕ) : ℝ := fubiniStudyHeight (n+12:ℝ) 1

def integerBoundary (n : ℕ) : ℤ := homogeneousBoundary (n+12:ℤ) 1

def integerSectionProximity (n : ℕ) : ℝ :=
  26*integerHeight n-Real.log |(integerBoundary n:ℝ)|

theorem integer_height_log_error (n : ℕ) :
    0 ≤ integerHeight n-Real.log (n+12:ℝ) ∧
      integerHeight n-Real.log (n+12:ℝ) ≤ Real.log 2/2 := by
  have hp : (0:ℝ) < n+12 := by positivity
  have hb : (1:ℝ) ≤ n+12 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h := fubiniStudyHeight_maximum_error
    (Or.inl hp.ne' : (n+12:ℝ) ≠ 0 ∨ (1:ℝ) ≠ 0)
  simpa [integerHeight,maximumHeight,abs_of_pos hp,max_eq_left hb] using h

theorem integerHeight_atTop : Tendsto integerHeight atTop atTop := by
  have hN : Tendsto (fun n : ℕ => (n+12:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 12 tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono (fun n => ?_) (Real.tendsto_log_atTop.comp hN)
  change Real.log (n+12:ℝ) ≤ integerHeight n
  linarith [(integer_height_log_error n).1]

theorem integerBoundary_cast (n : ℕ) :
    (integerBoundary n:ℝ) = PrymDoubleConic.criticalReal ((n+12:ℝ)^2) := by
  unfold integerBoundary
  rw [homogeneousBoundary_real _ _ (by norm_num : ((1:ℤ):ℝ) ≠ 0)]
  simp

theorem integerBoundary_ne_zero (n : ℕ) : integerBoundary n ≠ 0 := by
  intro hz
  have h : (integerBoundary n:ℝ) = 0 := by exact_mod_cast hz
  rw [integerBoundary_cast] at h
  have hn : 12 ≤ n+12 := by omega
  exact PrymDoubleConic.boundaryReal_ne_zero (n+12) hn (by simpa using h)

theorem integer_boundary_log_error (n : ℕ) :
    |Real.log |(integerBoundary n:ℝ)|-26*Real.log (n+12:ℝ)| ≤
      PrymDoubleConic.boundaryLogConstant := by
  rw [integerBoundary_cast]
  have h := PrymDoubleConic.boundary_log_error (n+12) (by omega)
  rw [PrymDoubleConic.boundaryReal_eval] at h
  simpa using h

theorem integer_proximity_error (n : ℕ) :
    |integerSectionProximity n| ≤
      13*Real.log 2+PrymDoubleConic.boundaryLogConstant := by
  obtain ⟨hhl,hhu⟩ := integer_height_log_error n
  obtain ⟨hbl,hbu⟩ := abs_le.mp (integer_boundary_log_error n)
  have hlog : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  unfold integerSectionProximity
  apply abs_le.mpr
  constructor <;> linarith

theorem integer_proximity_rate :
    Tendsto (fun n => integerSectionProximity n/integerHeight n)
      atTop (𝓝 (0:ℝ)) := by
  apply Transition.bounded_scaled_limit integerHeight_atTop
  simpa using integer_proximity_error

end ArithCoh.Parshin.PrymRothSlope
