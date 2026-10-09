import RequestProject.Parshin.HodgePatch.GramIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Scaling of genuine integral Gram matrices. A supplied residue identity
relates the weighted and plane forms; their compact Hodge realization remains
separate from this measure-theoretic theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory
namespace ArithCoh.Parshin.IterationTwentyOne
open HodgePatch

variable {X : Type*} [MeasurableSpace X]

theorem integral_gram_scale (mu : Measure X) (f : Fin 3→X→ℂ) (a : ℝ) :
    integralGram mu (fun i x => (a:ℂ)*f i x)=(a:ℂ)^2 • integralGram mu f := by
  ext i j
  change (∫ x, star ((a:ℂ)*f i x)*((a:ℂ)*f j x) ∂mu)=
    (a:ℂ)^2*(∫ x, star (f i x)*f j x ∂mu)
  have he (x : X) : star ((a:ℂ)*f i x)*((a:ℂ)*f j x)=
      (a:ℂ)^2*(star (f i x)*f j x) := by simp only [star_mul',Complex.star_def,Complex.conj_ofReal];ring
  simp_rw [he]
  exact integral_const_mul _ _

theorem integral_gram_det_scale (mu : Measure X) (f : Fin 3→X→ℂ) (a : ℝ) :
    (integralGram mu (fun i x => (a:ℂ)*f i x)).det.re=
      a^6*(integralGram mu f).det.re := by
  rw [integral_gram_scale,Matrix.det_smul]
  simp only [Fintype.card_fin,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- Actual plane residues that equal N^-1 times weighted residues have the
claimed N^-6 determinant factor, without a positivity or asymptotic premise. -/
theorem actual_residue_gram_scaling (mu : Measure X) {plane weighted : Fin 3→X→ℂ}
    (N : ℝ) (hresidue : ∀ i x, plane i x=(N⁻¹:ℝ)*weighted i x) :
    (integralGram mu plane).det.re=N⁻¹^6*(integralGram mu weighted).det.re := by
  have hf : plane=fun i x => (N⁻¹:ℝ)*weighted i x := by ext i x;exact hresidue i x
  rw [hf]
  exact integral_gram_det_scale mu weighted N⁻¹

/-- The finite-place lattice correction is retained as an independent term. -/
theorem height_frame_scaling {N gw gp h finite : ℝ} (hN : 0<N) (hg : 0<gw)
    (hscale : gp=N⁻¹^6*gw) (hheight : h=finite-Real.log gp/2) :
    h=3*Real.log N+finite-Real.log gw/2 := by
  rw [hheight,hscale,Real.log_mul (pow_ne_zero _ (inv_ne_zero (ne_of_gt hN))) (ne_of_gt hg),
    Real.log_pow,Real.log_inv]
  ring

/-- For the integral plane equation, the derivative is N times the weighted
Jacobian on the family. -/
theorem integral_plane_derivative {K : Type*} [Field K] {N s q y w : K}
    (hNs : N*s=1) (hfamily : q=s*w) :
    N^2*(2*q*(-2*y)-s^2*(4*y^3))=N*(2*w*(-2*y)-s*(4*y^3)) := by
  rw [hfamily]
  linear_combination (2*N*w*(-2*y)-N*s*(4*y^3))*hNs

end ArithCoh.Parshin.IterationTwentyOne
