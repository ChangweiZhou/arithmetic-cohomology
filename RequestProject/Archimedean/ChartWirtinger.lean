module

public import RequestProject.Archimedean.TestFunctionDerivative
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.StrongTopology

/-!
# The literal Wirtinger operator and continuous-dual transpose in one chart

The input is a smooth compactly supported complex-valued function on an open
subset of the complex plane. Its derivative is `(D₁ + i Dᵢ)/2`. The current
space is its complex continuous dual with the strong topology. This is a
chart-level scalar realization; no global coefficient bundle or analytic atlas
is supplied by these definitions. Evaluation is separately continuous; no
joint-continuity assertion is made.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Distributions Topology

namespace ArithCoh.Archimedean

/-- The test-function topology is also a complex vector-space topology.
The proof reduces complex scalar multiplication to the already continuous
real scalar multiplication and the continuous fixed multiplication by `i`. -/
instance chartTestContinuousSMul (Ω : Opens ℂ) : ContinuousSMul ℂ 𝓓(Ω, ℂ) where
  continuous_smul := by
    have hI : Continuous (fun f : 𝓓(Ω, ℂ) ↦ Complex.I • f) :=
      (TestFunction.postcompCLM (Complex.I • ContinuousLinearMap.id ℂ ℂ)).continuous
    have h := ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
      ((Complex.continuous_im.comp continuous_fst).smul (hI.comp continuous_snd))
    apply h.congr
    intro p
    apply TestFunction.ext
    intro z
    change (p.1.re : ℂ) * p.2 z + (p.1.im : ℂ) * (Complex.I * p.2 z) = p.1 * p.2 z
    rw [← mul_assoc, ← add_mul, Complex.re_add_im]

/-- Evaluation of a real derivative is complex-linear in its codomain. -/
def realDerivativeEval (v : ℂ) : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ where
  toFun A := A v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousLinearMap.apply ℝ ℂ v).continuous

@[simp] theorem realDerivativeEval_apply (v : ℂ) (A : ℂ →L[ℝ] ℂ) :
    realDerivativeEval v A = A v := rfl

/-- The anti-holomorphic derivative coefficient, with its fixed factor `1/2`. -/
def dbarCoefficient : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • (realDerivativeEval 1 + Complex.I • realDerivativeEval Complex.I)

@[simp] theorem dbarCoefficient_apply (A : ℂ →L[ℝ] ℂ) :
    dbarCoefficient A = (2 : ℂ)⁻¹ * (A 1 + Complex.I * A Complex.I) := rfl

/-- The literal local Wirtinger expression on an unbundled function. -/
def localDbar (f : ℂ → ℂ) (z : ℂ) : ℂ := dbarCoefficient (fderiv ℝ f z)

/-- The genuine continuous operator on chart test functions. -/
def chartDbar (Ω : Opens ℂ) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  (TestFunction.postcompCLM dbarCoefficient).comp (testFDerivCLM Ω)

@[simp] theorem chartDbar_apply (Ω : Opens ℂ) (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartDbar Ω f z = localDbar f z := rfl

theorem chartDbar_support (Ω : Opens ℂ) (f : 𝓓(Ω, ℂ)) :
    tsupport (chartDbar Ω f) ⊆ tsupport f :=
  (tsupport_comp_subset (map_zero dbarCoefficient) (fderiv ℝ f)).trans
    (tsupport_fderiv_subset ℝ)

theorem localDbar_id (z : ℂ) : localDbar id z = 0 := by
  simp [localDbar, fderiv_id, Complex.I_mul_I]

theorem localDbar_conj (z : ℂ) : localDbar star z = 1 := by
  change dbarCoefficient (fderiv ℝ Complex.conjCLE z) = 1
  rw [Complex.conjCLE.fderiv]
  simp [dbarCoefficient_apply, Complex.I_mul_I]
  norm_num

/-- Complex scalar chart currents: the actual continuous dual of test functions. -/
abbrev ChartCurrent (Ω : Opens ℂ) := 𝓓(Ω, ℂ) →L[ℂ] ℂ

/-- The negative transpose, constructed by precomposition with actual differentiation. -/
def chartCurrentDbar (Ω : Opens ℂ) : ChartCurrent Ω →L[ℂ] ChartCurrent Ω :=
  -(ContinuousLinearMap.precomp ℂ (chartDbar Ω))

@[simp] theorem chartCurrentDbar_apply (Ω : Opens ℂ) (T : ChartCurrent Ω)
    (f : 𝓓(Ω, ℂ)) :
    chartCurrentDbar Ω T f = -T (chartDbar Ω f) := rfl

/-- The dual transpose sign identity. Its integration/form interpretation is separate. -/
theorem chartCurrentDbar_transpose (Ω : Opens ℂ) (T : ChartCurrent Ω) (f : 𝓓(Ω, ℂ)) :
    T (chartDbar Ω f) + chartCurrentDbar Ω T f = 0 := by simp

theorem chartPairing_continuous_test (Ω : Opens ℂ) (T : ChartCurrent Ω) :
    Continuous (fun f : 𝓓(Ω, ℂ) ↦ T f) := T.continuous

theorem chartPairing_continuous_current (Ω : Opens ℂ) (f : 𝓓(Ω, ℂ)) :
    Continuous (fun T : ChartCurrent Ω ↦ T f) := continuous_eval_const f

end ArithCoh.Archimedean
