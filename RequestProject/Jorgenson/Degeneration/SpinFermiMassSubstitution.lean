module
public import RequestProject.Jorgenson.Degeneration.SpinComplexRadialPullback
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The original oriented collar coordinate is bijective onto the whole strip.
Its actual Jacobian transports logarithmic spin mass to radial Lebesgue mass. -/
@[expose] public noncomputable section
open Set MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

def inverseOrientedCoordinate (a s : ℝ) : ℝ := -Real.log (Real.tan (-a*s/2))

theorem orientedCoordinate_inverse {a : ℝ} (ha : 0 < a) {s : ℝ}
    (hs : s ∈ Ioo (-Real.pi/a) 0) :
    orientedCoordinate a (inverseOrientedCoordinate a s) = s := by
  have h0 : 0 < -a*s/2 := by nlinarith [hs.2]
  have hp : -a*s/2 < Real.pi/2 := by
    have hh := (div_lt_iff₀ ha).mp hs.1
    nlinarith
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two h0 hp
  unfold orientedCoordinate Cylinder.collarCoordinate inverseOrientedCoordinate
  rw [neg_neg,Real.exp_log ht,Real.arctan_tan (by linarith [Real.pi_pos]) hp]
  field_simp

theorem orientedCoordinate_image {a : ℝ} (ha : 0 < a) :
    orientedCoordinate a '' univ = Ioo (-Real.pi/a) 0 := by
  ext s
  constructor
  · rintro ⟨r,_,rfl⟩
    exact orientedCoordinate_mem ha r
  · intro hs
    exact ⟨inverseOrientedCoordinate a s,mem_univ _,orientedCoordinate_inverse ha hs⟩

theorem orientedCoordinate_strictMono {a : ℝ} (ha : 0 < a) :
    StrictMono (orientedCoordinate a) := by
  apply strictMono_of_deriv_pos
  intro r
  rw [(orientedCoordinate_deriv ha.ne' r).deriv]
  exact one_div_pos.mpr (mul_pos ha (Real.cosh_pos r))

/-- Genuine change of variables, valid for arbitrary complex radial profiles. -/
theorem complexFermiMass_lintegral {a : ℝ} (ha : 0 < a) (v : ℝ → ℂ) :
    (∫⁻ s in Ioo (-Real.pi/a) 0,
      ENNReal.ofReal (Collar.lam a s * ‖v s‖ ^ 2)) =
    ∫⁻ r, ENNReal.ofReal (‖complexRadialPullback a v r‖ ^ 2) := by
  rw [← orientedCoordinate_image ha]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun r _ => (orientedCoordinate_deriv ha.ne' r).hasDerivWithinAt)
    (fun x _ y _ h => (orientedCoordinate_strictMono ha).injective h)]
  rw [Measure.restrict_univ]
  apply lintegral_congr
  intro r
  dsimp only
  rw [abs_of_pos (one_div_pos.mpr (mul_pos ha (Real.cosh_pos r))),
    ← ENNReal.ofReal_mul (one_div_nonneg.mpr (mul_nonneg ha.le (Real.cosh_pos r).le)),
    oriented_lam ha.ne']
  congr 1
  unfold complexRadialPullback
  field_simp

theorem complexFermiMass_integral {a : ℝ} (ha : 0 < a) (v : ℝ → ℂ) :
    (∫ s in Ioo (-Real.pi/a) 0, Collar.lam a s * ‖v s‖ ^ 2) =
      ∫ r, ‖complexRadialPullback a v r‖ ^ 2 := by
  rw [← orientedCoordinate_image ha]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun r _ => (orientedCoordinate_deriv ha.ne' r).hasDerivWithinAt)
    (fun x _ y _ h => (orientedCoordinate_strictMono ha).injective h)]
  rw [Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [abs_of_pos (one_div_pos.mpr (mul_pos ha (Real.cosh_pos r))),smul_eq_mul,
    oriented_lam ha.ne']
  unfold complexRadialPullback
  field_simp

theorem complexLogRadiusMass_integral (a : ℝ) (v : ℝ → ℂ) :
    (∫ r in Ioi (0 : ℝ), Collar.lam a (Real.log r) / r * ‖v (Real.log r)‖ ^ 2) =
      ∫ s, Collar.lam a s * ‖v s‖ ^ 2 := by
  rw [← Real.range_exp,← image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun r _ => (Real.hasDerivAt_exp r).hasDerivWithinAt)
    (fun x _ y _ h => Real.exp_injective h)]
  rw [Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [abs_of_pos (Real.exp_pos s),smul_eq_mul,Real.log_exp]
  field_simp

end ArithCoh.Jorgenson.Degeneration.Spin
