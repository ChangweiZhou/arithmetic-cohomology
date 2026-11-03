import RequestProject.Parshin.PicardXLC.DeterminantFrame
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLC

/-- Actual determinant valuation of the candidate frame, without identifying
that frame with a geometric Hodge basis. -/
theorem frame_padic_order (p : ℕ) (s r : ℚ) :
    padicValRat p (stableFrameMatrix s r).det=padicValRat p s := by
  rw [stableFrameMatrix_det]

/-- Actual rational scalar-section order after dividing by the ninth power
of the stable-frame scalar. The discriminant order remains an explicit input. -/
theorem scalar_chi9_order {p : ℕ} [Fact p.Prime] (delta s : ℚ)
    (hd : delta≠0) (hs : s≠0)
    (horder : padicValRat p delta=6*padicValRat p s) :
    padicValRat p (delta^2/s^9)=3*padicValRat p s := by
  rw [padicValRat.div (pow_ne_zero _ hd) (pow_ne_zero _ hs),
    padicValRat.pow hd,padicValRat.pow hs,horder]
  ring

/-- If the discriminant is s^6 times an actual p-adic unit, its scalar order
is produced by multiplicativity, rather than assumed as the final conclusion. -/
theorem scalar_chi9_order_of_unit {p : ℕ} [Fact p.Prime] (delta s a : ℚ)
    (hs : s≠0) (ha : a≠0) (hu : padicValRat p a=0) (he : delta=s^6*a) :
    padicValRat p (delta^2/s^9)=3*padicValRat p s := by
  have hd : delta≠0 := by rw [he];exact mul_ne_zero (pow_ne_zero _ hs) ha
  apply scalar_chi9_order delta s hd hs
  rw [he,padicValRat.mul (pow_ne_zero _ hs) ha,padicValRat.pow hs,hu]
  ring

end ArithCoh.Parshin.PicardXLC
