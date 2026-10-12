module

public import RequestProject.Archimedean.WentworthDiskPowerSeries
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option autoImplicit false

/-! An actual interior harmonic field constructed from the two signed Fourier
halves of arbitrary circle L² data. Boundary convergence is a separate theorem. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open InnerProductSpace
open scoped ComplexConjugate

/-- The constant term is counted once, while all positive and negative modes
are retained. This is a literal complex-valued field on the Euclidean plane. -/
def diskFourierField (f : H) (ε : ℝ) (z : ℂ) : ℂ :=
  (positiveDiskSeries f).sum (z / ε) +
    conj ((negativeDiskSeries f).sum (z / ε)) + (-coeff f 0)

/-- Actual Euclidean harmonicity at every interior point, with positive radius
and no regularity premise on the boundary L² input. -/
theorem diskFourierField_harmonicAt (f : H) (ε : ℝ) (hε : 0 < ε)
    (z : ℂ) (hz : ‖z‖ < ε) : HarmonicAt (diskFourierField f ε) z := by
  have hz' : ‖z / (ε : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact (div_lt_one hε).mpr hz
  have hp : AnalyticAt ℂ (fun w : ℂ => (positiveDiskSeries f).sum (w / ε)) z :=
    (positiveDiskSeries_analyticAt f (z / ε) hz').comp (f := fun w : ℂ => w / (ε : ℂ))
      (analyticAt_id.div_const (c := (ε : ℂ)))
  have hn : AnalyticAt ℂ (fun w : ℂ => (negativeDiskSeries f).sum (w / ε)) z :=
    (negativeDiskSeries_analyticAt f (z / ε) hz').comp (f := fun w : ℂ => w / (ε : ℂ))
      (analyticAt_id.div_const (c := (ε : ℂ)))
  exact (hp.harmonicAt.add hn.harmonicAt_conj).add
    (analyticAt_const (v := -coeff f 0)).harmonicAt

end ArithCoh.Archimedean.WentworthCircle
end
