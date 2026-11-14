module

public import RequestProject.Jorgenson.ForwardComplexExpStability
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Jorgenson forward: the genuine summable two-dimensional theta majorant

This constructs an honest absolutely summable Z×Z second-moment Gaussian
from the existing pinned Mathlib Hurwitz-kernel summability theorems.
It is an analytic input, not an assumption named after the desired theta
perturbation estimate.  The source still awaits Lean compilation.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- The ordinary positive real Gaussian on Z. -/
def latticeGaussian (t : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)

/-- The quadratic Gaussian moment on Z. -/
def latticeGaussianSecond (t : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) ^ 2 * latticeGaussian t n

/-- Genuine integer-indexed Gaussian summability, not finite truncation. -/
theorem latticeGaussian_summable (t : ℝ) (ht : 0 < t) :
    Summable (latticeGaussian t) := by
  have h := HurwitzKernelBounds.summable_f_int 0 0 ht
  refine h.congr (fun n => ?_)
  simp [HurwitzKernelBounds.f_int, latticeGaussian]

/-- Actual second-moment summability from Mathlib's k=2 theorem. -/
theorem latticeGaussianSecond_summable (t : ℝ) (ht : 0 < t) :
    Summable (latticeGaussianSecond t) := by
  have h := HurwitzKernelBounds.summable_f_int 2 0 ht
  refine h.congr (fun n => ?_)
  simp [HurwitzKernelBounds.f_int, latticeGaussianSecond, latticeGaussian, sq_abs]

/-- The second-moment Gaussian is everywhere nonnegative. -/
theorem latticeGaussianSecond_nonneg (t : ℝ) (n : ℤ) :
    0 ≤ latticeGaussianSecond t n :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- A two-dimensional theta perturbation majorant assembled from the
product of a Gaussian with its SECOND moment (and its transpose). -/
def latticeGaussianMoment2 (t : ℝ) (p : ℤ × ℤ) : ℝ :=
  latticeGaussianSecond t p.1 * latticeGaussian t p.2 +
    latticeGaussian t p.1 * latticeGaussianSecond t p.2

/-- Exact equality with the Euclidean squared norm Gaussian. -/
theorem latticeGaussianMoment2_eq (t : ℝ) (p : ℤ × ℤ) :
    latticeGaussianMoment2 t p =
      ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
        Real.exp (-Real.pi * t *
          ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
  unfold latticeGaussianMoment2 latticeGaussianSecond latticeGaussian
  rw [show -Real.pi * t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) =
    (-Real.pi * (p.1 : ℝ) ^ 2 * t) +
      (-Real.pi * (p.2 : ℝ) ^ 2 * t) by ring, Real.exp_add]
  ring

/-- Actual, unconditional Z×Z summability of the second Gaussian moment.
No high-dimensional theta convergence or heat-kernel hypothesis enters. -/
theorem latticeGaussianMoment2_summable (t : ℝ) (ht : 0 < t) :
    Summable (latticeGaussianMoment2 t) := by
  have h0 := latticeGaussian_summable t ht
  have h2 := latticeGaussianSecond_summable t ht
  have h0pos : ∀ n : ℤ, 0 ≤ latticeGaussian t n :=
    fun _ => (Real.exp_pos _).le
  have h2pos : ∀ n : ℤ, 0 ≤ latticeGaussianSecond t n :=
    latticeGaussianSecond_nonneg t
  have hleft : Summable (fun p : ℤ × ℤ =>
      latticeGaussianSecond t p.1 * latticeGaussian t p.2) :=
    h2.mul_of_nonneg h0 h2pos h0pos
  have hright : Summable (fun p : ℤ × ℤ =>
      latticeGaussian t p.1 * latticeGaussianSecond t p.2) :=
    h0.mul_of_nonneg h2 h0pos h2pos
  exact hleft.add hright

/-- A concrete finite constant, DEFINED by a proved convergent infinite
Gaussian series; no mysterious bound is introduced as a structure field. -/
def thetaPeriodStabilityConstant (t : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, latticeGaussianMoment2 t p

theorem thetaPeriodStabilityConstant_nonneg (t : ℝ) :
    0 ≤ thetaPeriodStabilityConstant t := by
  unfold thetaPeriodStabilityConstant
  exact tsum_nonneg (fun p => add_nonneg
    (mul_nonneg (latticeGaussianSecond_nonneg t p.1) (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (latticeGaussianSecond_nonneg t p.2)))

/-- A genuine L1 majorant yields convergence and a quantitative bound
for two double series; the only hypothesis is a POINTWISE inequality,
which is supplied by the complex-exp lemma for concrete periods. -/
theorem thetaLattice_stability_of_pointwise
    (f g : ℤ × ℤ → ℂ) (t delta : ℝ)
    (ht : 0 < t) (hdelta : 0 ≤ delta)
    (hf : Summable f)
    (hpoint : ∀ p, ‖g p - f p‖ ≤
      2 * Real.pi * delta * latticeGaussianMoment2 t p) :
    Summable g ∧
      ‖(∑' p, g p) - (∑' p, f p)‖ ≤
        2 * Real.pi * delta * thetaPeriodStabilityConstant t := by
  have hM : Summable (fun p : ℤ × ℤ =>
      2 * Real.pi * delta * latticeGaussianMoment2 t p) :=
    (latticeGaussianMoment2_summable t ht).mul_left _
  have hdiff : Summable (fun p : ℤ × ℤ => g p - f p) :=
    hM.of_norm_bounded hpoint
  have hg : Summable g := by
    have h := hdiff.add hf
    convert h using 1 with p
    simp only [sub_add_cancel]
  refine ⟨hg, ?_⟩
  have htsum : (∑' p, g p) - (∑' p, f p) =
      ∑' p, (g p - f p) := (hg.tsum_sub hf).symm
  rw [htsum]
  simpa only [thetaPeriodStabilityConstant, tsum_mul_left] using
    (tsum_of_norm_bounded hM.hasSum hpoint)

end ArithCoh.Jorgenson.ForwardThetaGaussian
