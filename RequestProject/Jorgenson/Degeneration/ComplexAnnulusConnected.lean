module

public import RequestProject.Jorgenson.Degeneration.PlumbingHyperbolicNeck
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Connected.Basic

/-! # Connectedness of actual complex annuli

The exponential log-polar map exhibits a complex annulus as a continuous
image of a connected strip. The angular parameter is unrestricted, so no
continuous choice of argument is needed.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

theorem logPolarPoint_log_arg {z : ℂ} (hz : z ≠ 0) :
    logPolarPoint (Real.log ‖z‖) (Complex.arg z) = z := by
  calc
    logPolarPoint (Real.log ‖z‖) (Complex.arg z) = Complex.exp (Complex.log z) := by
      unfold logPolarPoint
      congr 1
    _ = z := Complex.exp_log hz

theorem logPolarPoint_strip_image {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (fun p : ℝ × ℝ => logPolarPoint p.1 p.2) '' (Ioo (Real.log r) (Real.log R) ×ˢ univ) =
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
  ext z
  constructor
  · rintro ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
    simp only [Set.mem_setOf_eq, logPolarPoint_norm]
    constructor
    · apply (Real.log_lt_log_iff hr (Real.exp_pos s)).mp
      rw [Real.log_exp]
      exact hs.1
    · apply (Real.log_lt_log_iff (Real.exp_pos s) hR).mp
      rw [Real.log_exp]
      exact hs.2
  · intro hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hr.trans hz.1)
    refine ⟨(Real.log ‖z‖, Complex.arg z), ⟨⟨?_, ?_⟩, mem_univ _⟩, logPolarPoint_log_arg hz0⟩
    · exact Real.log_lt_log hr hz.1
    · exact Real.log_lt_log (hr.trans hz.1) hz.2

theorem complex_annulus_isPreconnected {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
  rw [← logPolarPoint_strip_image hr hR]
  apply (isPreconnected_Ioo.prod isPreconnected_univ).image
  change ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) _
  exact (by fun_prop : Continuous (fun p : ℝ × ℝ =>
    Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))).continuousOn

end ArithCoh.Jorgenson.Degeneration.Plumbing
