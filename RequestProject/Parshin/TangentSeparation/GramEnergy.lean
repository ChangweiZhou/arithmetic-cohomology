module
public import RequestProject.Parshin.TangentSeparation.Gram
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.TangentSeparation

/-- Hermitian quadratic form of the actual three-by-three arrowhead matrix. -/
def gramEnergy (c1 c2 x y z : ℂ) : ℝ :=
  2*Complex.normSq x+Complex.normSq y+Complex.normSq z -
    2*(star x*(c1*y+c2*z)).re

theorem gram_lower_square_identity (a : ℝ) (c1 c2 x y z : ℂ)
    (ha : (1-a)*(2-a)=1) :
    (1-a)*(gramEnergy c1 c2 x y z-
      a*(Complex.normSq x+Complex.normSq y+Complex.normSq z)) =
    Complex.normSq ((1-a:ℝ)*y-star c1*x)+
      Complex.normSq ((1-a:ℝ)*z-star c2*x)+
      (1-(Complex.normSq c1+Complex.normSq c2))*Complex.normSq x := by
  simp [gramEnergy, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at ⊢
  linear_combination (x.re^2+x.im^2)*ha

theorem gram_upper_square_identity (b : ℝ) (c1 c2 x y z : ℂ)
    (hb : (b-1)*(b-2)=1) :
    (b-1)*(b*(Complex.normSq x+Complex.normSq y+Complex.normSq z)-
      gramEnergy c1 c2 x y z) =
    Complex.normSq ((b-1:ℝ)*y+star c1*x)+
      Complex.normSq ((b-1:ℝ)*z+star c2*x)+
      (1-(Complex.normSq c1+Complex.normSq c2))*Complex.normSq x := by
  simp [gramEnergy, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at ⊢
  linear_combination (x.re^2+x.im^2)*hb

/-- Uniform arrowhead quadratic-form bounds on the selected good region.
Identifying this form with an actual curve differential remains geometric work. -/
theorem good_region_energy_bounds (c1 c2 x y z : ℂ)
    (hs : Complex.normSq c1+Complex.normSq c2 ≤ 1) :
    (3-Real.sqrt 5)/2*(Complex.normSq x+Complex.normSq y+Complex.normSq z) ≤
      gramEnergy c1 c2 x y z ∧
    gramEnergy c1 c2 x y z ≤
      (3+Real.sqrt 5)/2*(Complex.normSq x+Complex.normSq y+Complex.normSq z) := by
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5:ℝ)
  have ha : (1-(3-Real.sqrt 5)/2)*(2-(3-Real.sqrt 5)/2)=1 := by nlinarith
  have hb : ((3+Real.sqrt 5)/2-1)*((3+Real.sqrt 5)/2-2)=1 := by nlinarith
  have hapos : 0 < 1-(3-Real.sqrt 5)/2 := by nlinarith
  have hbpos : 0 < (3+Real.sqrt 5)/2-1 := by linarith
  have hp : 0 ≤ (1-(Complex.normSq c1+Complex.normSq c2))*Complex.normSq x :=
    mul_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hl := gram_lower_square_identity ((3-Real.sqrt 5)/2) c1 c2 x y z ha
  have hu := gram_upper_square_identity ((3+Real.sqrt 5)/2) c1 c2 x y z hb
  have hL : 0 ≤ (1-(3-Real.sqrt 5)/2)*(gramEnergy c1 c2 x y z-
      (3-Real.sqrt 5)/2*(Complex.normSq x+Complex.normSq y+Complex.normSq z)) := by
    rw [hl]
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hp
  have hU : 0 ≤ ((3+Real.sqrt 5)/2-1)*((3+Real.sqrt 5)/2*
      (Complex.normSq x+Complex.normSq y+Complex.normSq z)-gramEnergy c1 c2 x y z) := by
    rw [hu]
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hp
  constructor
  · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hapos).mp hL)
  · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hbpos).mp hU)

/-- The Gram expression is the energy of the genuine Hilbert-space difference
linear map for unit tangent vectors; no curve is needed for this identification. -/
theorem difference_energy_gram {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u0 u1 u2 : E) (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1)
    (x y z : ℂ) :
    ‖x • u0-y • u1‖^2+‖x • u0-z • u2‖^2 =
      gramEnergy (inner ℂ u0 u1) (inner ℂ u0 u2) x y z := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  simp only [inner_smul_left, inner_smul_right, norm_smul, h0, h1, h2, mul_one]
  simp [gramEnergy, Complex.normSq_eq_norm_sq, mul_add, Complex.add_re,
    mul_assoc, mul_comm, mul_left_comm]
  ring

/-- Direct two-sided estimate for the Hilbert-space three-point difference map. -/
theorem difference_good_region_bounds {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u0 u1 u2 : E) (h0 : ‖u0‖ = 1) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1)
    (hs : Complex.normSq (inner ℂ u0 u1)+Complex.normSq (inner ℂ u0 u2) ≤ 1)
    (x y z : ℂ) :
    (3-Real.sqrt 5)/2*(‖x‖^2+‖y‖^2+‖z‖^2) ≤
      ‖x • u0-y • u1‖^2+‖x • u0-z • u2‖^2 ∧
    ‖x • u0-y • u1‖^2+‖x • u0-z • u2‖^2 ≤
      (3+Real.sqrt 5)/2*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  rw [difference_energy_gram u0 u1 u2 h0 h1 h2]
  simpa only [Complex.normSq_eq_norm_sq] using
    good_region_energy_bounds (inner ℂ u0 u1) (inner ℂ u0 u2) x y z hs

end ArithCoh.Parshin.TangentSeparation
