module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The Laplacian under holomorphic changes of variable

For `F : ℂ → ℂ` complex-analytic at `x` and `f : ℂ → E` of class `C²` (over `ℝ`) at `F x`,

`Δ (f ∘ F) x = |F'(x)|² · (Δ f)(F x)`

(`laplacian_comp_holomorphic`), with Mathlib's Laplacian `Δ = ∂₁² + ∂ᵢ²` on `ℂ = ℝ²`.
The form for the "Hessian trace" `D²f(1,1) + D²f(I,I)` is `hessTrace_comp_holomorphic`.

Proof: `D(f ∘ F)(y) = Df(F y) ∘ (F'(y) ·)` near `x`, so
`D²(f ∘ F)(x)(v, v) = D²f(F x)(F' v, F' v) + Df(F x)(F'' v²)`; summing over `v = 1, I` kills the
`F''` term (`1 + I² = 0`), and the symmetry of `D²f` gives
`D²f(a, a) + D²f(Ia, Ia) = |a|² (D²f(1,1) + D²f(I,I))`.
-/

@[expose] public noncomputable section

open Complex Filter Topology InnerProductSpace Laplacian

namespace ArithCoh.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hessian trace `B(1,1) + B(I,I)` of a symmetric bilinear form is rotation invariant up to
`|a|²`: `B(a,a) + B(Ia,Ia) = |a|² (B(1,1) + B(I,I))`. -/
theorem hessTrace_rotation {B : ℂ →L[ℝ] ℂ →L[ℝ] E} (hB : ∀ u v, B u v = B v u) (a : ℂ) :
    B a a + B (I * a) (I * a) = (‖a‖ ^ 2) • (B 1 1 + B I I) := by
  obtain ⟨α, β, rfl⟩ : ∃ α β : ℝ, a = α • (1 : ℂ) + β • I :=
    ⟨a.re, a.im, by apply Complex.ext <;> simp⟩
  have hIa : I * (α • (1 : ℂ) + β • I) = (-β) • (1 : ℂ) + α • I := by
    apply Complex.ext <;> simp
  have hn : ‖α • (1 : ℂ) + β • I‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [hIa, hn]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  rw [hB I 1]
  module

/-- The real derivative of a holomorphic map is multiplication by `F'`. -/
theorem fderiv_real_of_differentiableAt {F : ℂ → ℂ} {y : ℂ} (h : DifferentiableAt ℂ F y) :
    fderiv ℝ F y = ContinuousLinearMap.mul ℝ ℂ (deriv F y) := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  ext v
  simp [mul_comm]

/-- **Second derivative of `f ∘ F`** in the direction `v` (holomorphic `F`). -/
theorem fderiv_fderiv_comp_holomorphic {f : ℂ → E} {F : ℂ → ℂ} {x : ℂ}
    (hF : AnalyticAt ℂ F x) (hf : ContDiffAt ℝ 2 f (F x)) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (f ∘ F)) x v v =
      fderiv ℝ (fderiv ℝ f) (F x) (deriv F x * v) (deriv F x * v) +
        fderiv ℝ f (F x) (deriv (deriv F) x * v * v) := by
  -- near `x`: `F` analytic, `f` differentiable at `F y`
  have hFev : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ F y := hF.eventually_analyticAt
  have hf1 : ∀ᶠ w in 𝓝 (F x), DifferentiableAt ℝ f w :=
    (hf.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
  have hfF : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (F y) :=
    hF.continuousAt.eventually hf1
  set M : ℂ → ℂ →L[ℝ] ℂ := fun y => ContinuousLinearMap.mul ℝ ℂ (deriv F y) with hM
  have hD : fderiv ℝ (f ∘ F) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (F y)).comp (M y) := by
    filter_upwards [hFev, hfF] with y hy hfy
    rw [fderiv_comp y hfy (hy.differentiableAt.restrictScalars ℝ),
      fderiv_real_of_differentiableAt hy.differentiableAt]
  -- derivative of `y ↦ Df(F y)`
  have hDf : HasFDerivAt (fun y => fderiv ℝ f (F y))
      ((fderiv ℝ (fderiv ℝ f) (F x)).comp (M x)) x := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (F x) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 := h1.hasFDerivAt.comp x
      (hF.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    convert h2 using 2
    ext v
    simp [hM, mul_comm]
  -- derivative of `y ↦ M y`
  have hMd : HasFDerivAt M
      ((ContinuousLinearMap.mul ℝ ℂ).comp (ContinuousLinearMap.mul ℝ ℂ (deriv (deriv F) x))) x := by
    have hF' : AnalyticAt ℂ (deriv F) x := hF.deriv
    have h2 := (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp x
      (hF'.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    convert h2 using 2
    ext v
    simp [mul_comm]
  have hC := hDf.clm_comp hMd
  rw [hD.fderiv_eq, hC.fderiv]
  simp [hM, mul_comm]
  abel

/-- **Hessian-trace chain rule**: `D²(f∘F)(1,1) + D²(f∘F)(I,I) = |F'|² (D²f(1,1) + D²f(I,I))`. -/
theorem hessTrace_comp_holomorphic {f : ℂ → E} {F : ℂ → ℂ} {x : ℂ}
    (hF : AnalyticAt ℂ F x) (hf : ContDiffAt ℝ 2 f (F x)) :
    fderiv ℝ (fderiv ℝ (f ∘ F)) x 1 1 + fderiv ℝ (fderiv ℝ (f ∘ F)) x I I =
      (‖deriv F x‖ ^ 2) • (fderiv ℝ (fderiv ℝ f) (F x) 1 1 +
        fderiv ℝ (fderiv ℝ f) (F x) I I) := by
  rw [fderiv_fderiv_comp_holomorphic hF hf, fderiv_fderiv_comp_holomorphic hF hf]
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have hrot := hessTrace_rotation (B := fderiv ℝ (fderiv ℝ f) (F x)) (fun u v => hsym u v)
    (deriv F x)
  have h0 : fderiv ℝ f (F x) (deriv (deriv F) x * 1 * 1) +
      fderiv ℝ f (F x) (deriv (deriv F) x * I * I) = 0 := by
    rw [← map_add]
    have : deriv (deriv F) x * 1 * 1 + deriv (deriv F) x * I * I = 0 := by
      rw [mul_assoc _ I I, Complex.I_mul_I]; ring
    rw [this, map_zero]
  rw [← hrot, mul_one, mul_comm (deriv F x) I]
  calc _ = (fderiv ℝ (fderiv ℝ f) (F x) (deriv F x) (deriv F x) +
        fderiv ℝ (fderiv ℝ f) (F x) (I * deriv F x) (I * deriv F x)) +
        (fderiv ℝ f (F x) (deriv (deriv F) x * 1 * 1) +
          fderiv ℝ f (F x) (deriv (deriv F) x * I * I)) := by abel
    _ = _ := by rw [h0, add_zero]

/-- **Chain rule for the Laplacian** under a holomorphic map:
`Δ (f ∘ F) x = |F'(x)|² · Δ f (F x)`. -/
theorem laplacian_comp_holomorphic {f : ℂ → E} {F : ℂ → ℂ} {x : ℂ}
    (hF : AnalyticAt ℂ F x) (hf : ContDiffAt ℝ 2 f (F x)) :
    Δ (f ∘ F) x = (‖deriv F x‖ ^ 2) • Δ f (F x) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hessTrace_comp_holomorphic hF hf

end ArithCoh.Analysis
