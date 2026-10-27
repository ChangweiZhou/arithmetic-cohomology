module

public import RequestProject.Jorgenson.ForwardPlumbingCollar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jorgenson forward: exact logarithmic integrals on the plumbing cylinder

We parametrise a collar path by the exponential of an affine logarithm.
The logarithmic one-form has constant pullback. This proves the exact
A-cycle winding coefficient and B-cylinder log(tau) contribution locally,
prior to global construction of normalized holomorphic differentials.

The complex log in the crossing path selects the cut-disc branch used in
Proposition 2.2; changing that branch changes the period by an integer.

These are uncompiled source drafts, not claimed kernel-certified.
-/

@[expose] public noncomputable section

open scoped Interval

namespace ArithCoh.Jorgenson.ForwardPlumbing

/-- Exponential line in logarithmic coordinates; an actual path in C^*. -/
def expCollarPath (L0 L1 : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (L0 + (t : ℂ) * (L1 - L0))

/-- The path avoids the node at every parameter value. -/
theorem expCollarPath_ne_zero (L0 L1 : ℂ) (t : ℝ) :
    expCollarPath L0 L1 t ≠ 0 := by
  exact Complex.exp_ne_zero _

/-- Actual real-parameter derivative of the complex exponential path. -/
theorem expCollarPath_hasDerivAt (L0 L1 : ℂ) (t : ℝ) :
    HasDerivAt (expCollarPath L0 L1)
      (Complex.exp (L0 + (t : ℂ) * (L1 - L0)) * (L1 - L0)) t := by
  have hlinear : HasDerivAt (fun s : ℂ => L0 + s * (L1 - L0))
      (L1 - L0) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const (L1 - L0)).const_add L0
  simpa only [expCollarPath] using hlinear.cexp.comp_ofReal

/-- The key non-circular result: the pullback of dz/z is constant. -/
theorem expCollarPath_log_deriv (L0 L1 : ℂ) (t : ℝ) :
    deriv (expCollarPath L0 L1) t / expCollarPath L0 L1 t = L1 - L0 := by
  rw [(expCollarPath_hasDerivAt L0 L1 t).deriv]
  unfold expCollarPath
  field_simp [Complex.exp_ne_zero]

/-- Exact interval integral of dz/z along the actual parameterized collar path. -/
theorem expCollarPath_log_integral (L0 L1 : ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      deriv (expCollarPath L0 L1) t / expCollarPath L0 L1 t) = L1 - L0 := by
  simp_rw [expCollarPath_log_deriv]
  simp


/-- Regular holomorphic term `dz` integrates to the finite endpoint
    difference, unlike the logarithmic term `dz/z`. This is the k=0
    case of the exact primitive formula for a regular Laurent series. -/
theorem expCollarPath_regular_integral (L0 L1 : ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1, deriv (expCollarPath L0 L1) t) =
      Complex.exp L1 - Complex.exp L0 := by
  let v : ℝ → ℂ := fun t =>
    Complex.exp (L0 + (t : ℂ) * (L1 - L0)) * (L1 - L0)
  have hDeriv (t : ℝ) : HasDerivAt (expCollarPath L0 L1) (v t) t :=
    expCollarPath_hasDerivAt L0 L1 t
  have hCont : ContinuousOn v (Set.uIcc (0 : ℝ) 1) := by
    dsimp [v]
    fun_prop
  have hIntegral : IntervalIntegrable v MeasureTheory.volume 0 1 :=
    hCont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := expCollarPath L0 L1) (f' := v) (a := (0 : ℝ)) (b := 1)
    (fun t _ => hDeriv t) hIntegral
  have hEq (t : ℝ) : deriv (expCollarPath L0 L1) t = v t :=
    (hDeriv t).deriv
  simp_rw [hEq]
  simpa [expCollarPath] using hFTC

/-- The vanishing A-cycle on the collar is the exponential of a full turn. -/
def vanishingLoop (eps : ℝ) (t : ℝ) : ℂ :=
  expCollarPath (Real.log eps : ℂ)
    ((Real.log eps : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) t

/-- The exponential vanishing-cycle path really closes after one turn. -/
theorem vanishingLoop_closed (eps : ℝ) :
    vanishingLoop eps 1 = vanishingLoop eps 0 := by
  change Complex.exp ((Real.log eps : ℂ) +
      (1 : ℂ) * (((Real.log eps : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) -
        (Real.log eps : ℂ))) =
    Complex.exp ((Real.log eps : ℂ) +
      (0 : ℂ) * (((Real.log eps : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) -
        (Real.log eps : ℂ)))
  simp only [one_mul, zero_mul, add_zero]
  rw [show (Real.log eps : ℂ) +
      ((Real.log eps : ℂ) + 2 * (Real.pi : ℂ) * Complex.I -
        (Real.log eps : ℂ)) =
      (Real.log eps : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by ring]
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Its logarithmic period is exactly 2*pi*i. -/
theorem vanishingLoop_log_integral (eps : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      deriv (vanishingLoop eps) t / vanishingLoop eps t) =
        2 * (Real.pi : ℂ) * Complex.I := by
  simpa [vanishingLoop] using
    expCollarPath_log_integral (Real.log eps : ℂ)
      ((Real.log eps : ℂ) + 2 * (Real.pi : ℂ) * Complex.I)

/-- With residue 1/(2*pi*i), the A-cycle period is one. -/
theorem vanishingLoop_normalized_period (eps : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (deriv (vanishingLoop eps) t / vanishingLoop eps t) /
        (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  have hn := periodNormalization_ne_zero
  have hconst (t : ℝ) :
      (deriv (vanishingLoop eps) t / vanishingLoop eps t) /
        (2 * (Real.pi : ℂ) * Complex.I) = 1 := by
    unfold vanishingLoop
    rw [expCollarPath_log_deriv]
    apply (div_eq_one_iff_eq hn).2
    ring
  simp_rw [hconst]
  simp

/-- Longitudinal path crossing the plumbing collar on a fixed log branch.
    It starts at eps and ends at tau/eps for tau!=0, eps>0. -/
def crossingPath (tau : ℂ) (eps : ℝ) (t : ℝ) : ℂ :=
  expCollarPath (Real.log eps : ℂ)
    (Complex.log tau - (Real.log eps : ℂ)) t

/-- Start point of the crossing path. -/
theorem crossingPath_start (tau : ℂ) (eps : ℝ) (heps : 0 < eps) :
    crossingPath tau eps 0 = (eps : ℂ) := by
  change Complex.exp ((Real.log eps : ℂ) +
    (0 : ℂ) * ((Complex.log tau - (Real.log eps : ℂ)) - (Real.log eps : ℂ))) = _
  simp only [zero_mul, add_zero]
  rw [← Complex.ofReal_exp, Real.exp_log heps]

/-- End point of the crossing path in the other collar chart. -/
theorem crossingPath_end (tau : ℂ) (eps : ℝ)
    (htau : tau ≠ 0) (heps : 0 < eps) :
    crossingPath tau eps 1 = tau / (eps : ℂ) := by
  change Complex.exp ((Real.log eps : ℂ) +
    (1 : ℂ) * ((Complex.log tau - (Real.log eps : ℂ)) - (Real.log eps : ℂ))) = _
  simp only [one_mul]
  rw [show (Real.log eps : ℂ) +
      ((Complex.log tau - (Real.log eps : ℂ)) - (Real.log eps : ℂ)) =
      Complex.log tau - (Real.log eps : ℂ) by ring]
  rw [Complex.exp_sub, Complex.exp_log htau, ← Complex.ofReal_exp, Real.exp_log heps]

/-- The exact universal log(tau) contribution to the B-period. -/
theorem crossingPath_log_integral (tau : ℂ) (eps : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      deriv (crossingPath tau eps) t / crossingPath tau eps t) =
      Complex.log tau - 2 * (Real.log eps : ℂ) := by
  have h := expCollarPath_log_integral (Real.log eps : ℂ)
    (Complex.log tau - (Real.log eps : ℂ))
  have hfun : crossingPath tau eps =
      expCollarPath (Real.log eps : ℂ)
        (Complex.log tau - (Real.log eps : ℂ)) := rfl
  rw [hfun, h]
  ring

/-- Local normalized differential c dz/z has exactly the logarithmic
    singularity 1/(2*pi*i) log(tau) on the longitudinal cylinder. -/
theorem crossingPath_normalized_period (tau : ℂ) (eps : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (deriv (crossingPath tau eps) t / crossingPath tau eps t) /
        (2 * (Real.pi : ℂ) * Complex.I)) =
      (Complex.log tau - 2 * (Real.log eps : ℂ)) /
        (2 * (Real.pi : ℂ) * Complex.I) := by
  have heq (t : ℝ) :
      (deriv (crossingPath tau eps) t / crossingPath tau eps t) /
        (2 * (Real.pi : ℂ) * Complex.I) =
      (Complex.log tau - 2 * (Real.log eps : ℂ)) /
        (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold crossingPath
    rw [expCollarPath_log_deriv]
    ring
  simp_rw [heq]
  simp

end ArithCoh.Jorgenson.ForwardPlumbing
