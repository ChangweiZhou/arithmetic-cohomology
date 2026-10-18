module

public import RequestProject.Archimedean.WentworthPlumbingBalancedRadiusNormal
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

/-!
# The balanced plumbing seam uses the phase of the ACTUAL complex parameter

The preceding construction checked the holomorphic identity
 z_plus(theta) * z_minus(phi-theta) = r^2 * exp(i*phi).
This source removes the apparently free phase phi and radius r:
for EVERY ORIGINAL complex parameter t, take r=sqrt(||t||)
and phi=t.arg. Mathlib's exact complex polar decomposition
then proves r^2 exp(i*phi)=t, including t=0.

For t!=0 the actual reciprocal plumbing coordinate
  z_minus=t/z_plus
coincides pointwise with the balanced opposite-angle
parametrization on the TRUE Euclidean circle. The two
circle maps are not arbitrarily declared boundary sewing
operators; they come from the SAME literal equation zw=t.

This is LOCAL holomorphic coordinate geometry. It is not a
construction of a globally compact smoothing surface or a
metric determinant.

SOURCE ONLY: no Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- The balanced radius and phase are no longer free: they
recover the actual original complex plumbing parameter t. -/
theorem phasePlumbingParameter_balanced_eq
    (t : ℂ) :
    phasePlumbingParameter (balancedRadius t) t.arg = t := by
  unfold phasePlumbingParameter
  rw [balancedRadius_sq]
  rw [mul_comm Complex.I (t.arg : ℂ)]
  exact Complex.norm_mul_exp_arg_mul_I t

/-- The ORIGINAL two balanced complex coordinate parametrizations
satisfy z_plus * z_minus = t, not merely a new parameter
selected to make the product equation tautological. -/
theorem balanced_circlePoint_product_eq
    (t : ℂ) (theta : ℝ) :
    circlePoint (balancedRadius t) theta *
      circlePoint (balancedRadius t) (t.arg - theta) = t := by
  calc
    _ = phasePlumbingParameter (balancedRadius t) t.arg :=
      circlePoint_plumbing_product (balancedRadius t) t.arg theta
    _ = t := phasePlumbingParameter_balanced_eq t

/-- The plus-chart physical balanced boundary circle is
nonvanishing when the original plumbing parameter is nonzero. -/
theorem balanced_circlePoint_ne_zero
    (t : ℂ) (ht : t ≠ 0) (theta : ℝ) :
    circlePoint (balancedRadius t) theta ≠ 0 := by
  unfold circlePoint
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (balancedRadius_pos t ht)))
    (Complex.exp_ne_zero _)

/-- Exact match of the ORIGINAL holomorphic plumbing
coordinate exchange z_minus=t/z_plus with the balanced
angular reversal theta_minus=arg(t)-theta_plus.

No independent isometry or chosen phase appears in the
conclusion, and the proof uses the actual reciprocal map. -/
theorem plumbingExchange_balanced_circlePoint
    (t : ℂ) (ht : t ≠ 0) (theta : ℝ) :
    plumbingExchange t (circlePoint (balancedRadius t) theta) =
      circlePoint (balancedRadius t) (t.arg - theta) := by
  unfold plumbingExchange
  apply (div_eq_iff (balanced_circlePoint_ne_zero t ht theta)).mpr
  rw [mul_comm]
  exact (balanced_circlePoint_product_eq t theta).symm

/-- The two balanced angular boundary parametrizations have
the same physical local Euclidean radius sqrt(||t||).
This equality is coordinate geometric, not an assumed equality
of global Arakelov surface densities. -/
theorem balanced_circlePoint_outer_norm
    (t : ℂ) (ht : t ≠ 0) (theta : ℝ) :
    ‖circlePoint (balancedRadius t) (t.arg - theta)‖ =
      balancedRadius t := by
  rw [← plumbingExchange_balanced_circlePoint t ht theta]
  apply plumbingExchange_balanced_norm t _ ht
  unfold circlePoint
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (balancedRadius_pos t ht)]
  simp

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
