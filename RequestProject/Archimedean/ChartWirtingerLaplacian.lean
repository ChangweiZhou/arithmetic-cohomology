module

public import RequestProject.Archimedean.ChartWeightedAdjointEnergy
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The actual local Wirtinger factor

The real Hessian trace in the coordinate directions `1` and `i` is the
Euclidean Laplacian. For a complex-valued function that is real `C²` at the
point, the literal operators already defined in this project satisfy
`localDpartial (localDbar f) = (1/4) Δ_E f`. Mixed-partial symmetry is deduced
from Mathlib's second-derivative symmetry theorem, not assumed.

The last identity consequently gives the local Faltings normalization:
`(2/π) (-(1/ρ) ∂∂bar f) = -(1/(2πρ)) Δ_E f`.
Here `ρ` is an arbitrary real coefficient at the point. This is an identity
of differential expressions only; no canonical density or global closed
operator is identified by this file.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace ArithCoh.Archimedean

/-- The Euclidean Laplacian is the trace of the actual real Hessian in the
standard coordinate directions of the complex plane. -/
def localEuclideanLaplacian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ (fderiv ℝ f) z 1 1 +
    fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I

/-- Differentiating evaluation of the actual first derivative produces the
corresponding entry of the actual second derivative. -/
theorem fderiv_realDirectionalDerivative_apply {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (v w : ℂ) :
    fderiv ℝ (fun u => fderiv ℝ f u v) z w =
      fderiv ℝ (fderiv ℝ f) z w v := by
  change fderiv ℝ (((realDerivativeEval v).restrictScalars ℝ) ∘ fderiv ℝ f) z w = _
  rw [fderiv_comp z ((realDerivativeEval v).restrictScalars ℝ).differentiableAt hf,
    ContinuousLinearMap.fderiv]
  rfl

/-- The Hessian-trace definition is literally the sum of the second real
coordinate directional derivatives. -/
theorem localEuclideanLaplacian_eq_directional {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    localEuclideanLaplacian f z =
      fderiv ℝ (fun u => fderiv ℝ f u 1) z 1 +
        fderiv ℝ (fun u => fderiv ℝ f u Complex.I) z Complex.I := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_realDirectionalDerivative_apply hd 1 1,
    fderiv_realDirectionalDerivative_apply hd Complex.I Complex.I]
  rfl

/-- The derivative of the existing anti-holomorphic coefficient is obtained
by applying that same coefficient map to the actual real Hessian. -/
theorem localDbar_fderiv_apply {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (v : ℂ) :
    fderiv ℝ (localDbar f) z v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z v 1 +
        Complex.I * fderiv ℝ (fderiv ℝ f) z v Complex.I) := by
  change fderiv ℝ ((dbarCoefficient.restrictScalars ℝ) ∘ fderiv ℝ f) z v = _
  rw [fderiv_comp z (dbarCoefficient.restrictScalars ℝ).differentiableAt hf,
    ContinuousLinearMap.fderiv]
  rfl

/-- The literal local Wirtinger composition has the factor `1/4`.
The `C²` assumption supplies both differentiability of the first derivative
and symmetry of the second derivative. -/
theorem localDpartial_localDbar_eq_quarter_laplacian {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    localDpartial (localDbar f) z = (1 / 4 : ℂ) * localEuclideanLaplacian f z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsym : fderiv ℝ (fderiv ℝ f) z 1 Complex.I =
      fderiv ℝ (fderiv ℝ f) z Complex.I 1 :=
    (hf.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  unfold localDpartial
  rw [localDbar_fderiv_apply hd 1, localDbar_fderiv_apply hd Complex.I, hsym]
  calc
    _ = (1 / 4 : ℂ) * (fderiv ℝ (fderiv ℝ f) z 1 1 -
        Complex.I * Complex.I * fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I) := by ring
    _ = _ := by
      simp only [Complex.I_mul_I, neg_one_mul, sub_neg_eq_add, localEuclideanLaplacian]

/-- Open-chart localization uses only `C²` on that chart. -/
theorem localDpartial_localDbar_eq_quarter_laplacian_on {f : ℂ → ℂ}
    {s : Set ℂ} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) {z : ℂ} (hz : z ∈ s) :
    localDpartial (localDbar f) z = (1 / 4 : ℂ) * localEuclideanLaplacian f z :=
  localDpartial_localDbar_eq_quarter_laplacian (hf.contDiffAt (hs.mem_nhds hz))

/-- Multiplying the actual local formal expression by `2/π` gives precisely
`-(1/(2πρ)) Δ_E`. This algebraic normalization even permits `ρ = 0` under
Lean's total inverse convention, without asserting a geometric interpretation
there. In applications a positive density supplies the usual interpretation. -/
theorem localDpartial_localDbar_faltings_normalization {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (ρ : ℝ) :
    (2 / (Real.pi : ℂ)) * (-(ρ : ℂ)⁻¹ * localDpartial (localDbar f) z) =
      -(2 * (Real.pi : ℂ) * (ρ : ℂ))⁻¹ * localEuclideanLaplacian f z := by
  rw [localDpartial_localDbar_eq_quarter_laplacian hf]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end ArithCoh.Archimedean
