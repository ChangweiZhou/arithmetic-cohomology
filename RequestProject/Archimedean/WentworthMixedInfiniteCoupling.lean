module

public import RequestProject.Archimedean.WentworthMixedInfiniteEnergy
public import RequestProject.Archimedean.WentworthInfiniteFourierUnbounded

set_option autoImplicit false

/-!
# Detect a genuine off-diagonal Fourier coupling in the actual extension

The Green-positive boundary matrix P=[[2,1],[1,3]] has an off-diagonal
entry, but a separate theorem should verify that its harmonic propagation
really mixes Fourier frequencies, rather than merely the boundary input.

A unit input at frequency n=1 has zero coefficient at n=2.
At positive inward time, its propagated n=2 coefficient is
  sinh(2*t)/2 > 0.
The earlier *diagonal* exterior-disk propagation keeps that
coefficient identically zero. This is a literal, computed
noncommutation/frequency-mixing witness on infinite raw sequences.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthMixed

open ArithCoh.Archimedean.WentworthFourierDomain

theorem blockOf_singleMode_one :
    blockOf (singleMode 1) = fun i : Fin 2 => if i = 0 then 1 else 0 := by
  funext i
  fin_cases i <;> simp [blockOf, singleMode]

/-- Harmonic propagation of a pure n=1 Fourier coefficient creates
a genuine n=2 coefficient through the non-diagonal exterior P. -/
theorem mixedForward_pureModeOne_two (t : ℝ) :
    mixedForward t (singleMode 1) 2 =
      Real.sinh (2 * t) / 2 := by
  have hP : (coupledP (blockOf (singleMode 1))) 1 = 1 := by
    rw [blockOf_singleMode_one]
    exact coupledP_cross_frequency
  rw [mixedForward_two]
  change Real.cosh (2 * t) * (singleMode 1 2) +
      Real.sinh (2 * t) *
        (((coupledP (blockOf (singleMode 1))) 1) / 2) =
    Real.sinh (2 * t) / 2
  rw [hP]
  simp [singleMode, div_eq_mul_inv]

theorem mixedForward_pureModeOne_two_pos (t : ℝ) (ht : 0 < t) :
    0 < mixedForward t (singleMode 1) 2 := by
  rw [mixedForward_pureModeOne_two]
  exact div_pos
    (Real.sinh_pos_iff.mpr
      (mul_pos (by norm_num : (0 : ℝ) < 2) ht))
    (by norm_num)

/-- Unlike the old exterior-disk Fourier model, the new infinite
continuation is *not* diagonal in the original radial Fourier basis. -/
theorem mixedForward_not_diagonal (t : ℝ) (ht : 0 < t) :
    mixedForward t (singleMode 1) ≠ inward t (singleMode 1) := by
  intro h
  have h2 := congrFun h 2
  have hz : inward t (singleMode 1) 2 = 0 := by
    simp [inward, singleMode]
  rw [hz] at h2
  exact (ne_of_gt (mixedForward_pureModeOne_two_pos t ht)) h2

end ArithCoh.Archimedean.WentworthMixed

end
