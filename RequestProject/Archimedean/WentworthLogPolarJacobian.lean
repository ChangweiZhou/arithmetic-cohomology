module

public import RequestProject.Archimedean.WentworthLogPolarLaplacian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

set_option autoImplicit false

/-!
# The actual positive Jacobian of logarithmic polar coordinates

Compose the real exponential radial map with Mathlib's actual polar map.
The determinant of the actual Fréchet derivative is exp(2t), exactly the
factor already proved for Dirichlet energy and the Laplacian.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

/-- Exponentiate the radial coordinate before the ordinary polar map. -/
def radialExp (p : Plane) : Plane := (Real.exp p.1, p.2)

/-- The explicit derivative of the radial exponential coordinate map. -/
def radialExpDeriv (p : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.exp p.1, 0; 0, 1]).toContinuousLinearMap

private theorem hasFDerivAt_radialExp (p : Plane) :
    HasFDerivAt radialExp (radialExpDeriv p) p := by
  rw [radialExpDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  simpa only [zero_smul, one_smul, add_zero, zero_add] using
    ((Real.hasDerivAt_exp p.1).comp_hasFDerivAt p hasFDerivAt_fst).prodMk
      (hasFDerivAt_snd : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p)

private theorem det_radialExpDeriv (p : Plane) :
    (radialExpDeriv p).det = Real.exp p.1 := by
  simp only [radialExpDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]

/-- The derivative is the actual composition of the two geometric coordinate maps. -/
theorem hasFDerivAt_logPolar_explicit (p : Plane) :
    HasFDerivAt logPolar
      ((fderivPolarCoordSymm (Real.exp p.1, p.2)).comp (radialExpDeriv p)) p :=
  (hasFDerivAt_polarCoord_symm (radialExp p)).comp p (hasFDerivAt_radialExp p)

/-- The actual area Jacobian, not a supplied conformal density. -/
theorem det_fderiv_logPolar (p : Plane) :
    (fderiv ℝ logPolar p).det = Real.exp (2 * p.1) := by
  rw [(hasFDerivAt_logPolar_explicit p).fderiv]
  change LinearMap.det
    ((fderivPolarCoordSymm (Real.exp p.1, p.2)).toLinearMap.comp
      (radialExpDeriv p).toLinearMap) = _
  rw [LinearMap.det_comp]
  change (fderivPolarCoordSymm (Real.exp p.1, p.2)).det * (radialExpDeriv p).det = _
  rw [det_fderivPolarCoordSymm, det_radialExpDeriv]
  change Real.exp p.1 * Real.exp p.1 = Real.exp (2 * p.1)
  rw [two_mul, Real.exp_add]

theorem det_fderiv_logPolar_pos (p : Plane) : 0 < (fderiv ℝ logPolar p).det := by
  rw [det_fderiv_logPolar]
  exact Real.exp_pos _

/-- The transformed energy is exactly the Jacobian-weighted actual Cartesian energy. -/
theorem energy_logPullback_eq_jacobian {u : Plane → ℝ} (hu : Differentiable ℝ u) (p : Plane) :
    energy (logPullback u) p = |(fderiv ℝ logPolar p).det| * energy u (logPolar p) := by
  rw [energy_logPullback hu, det_fderiv_logPolar, abs_of_pos (Real.exp_pos _)]

/-- The same proved positive Jacobian controls the actual Laplacian transformation. -/
theorem laplace_logPullback_eq_jacobian {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (p : Plane) :
    laplace (logPullback u) p = |(fderiv ℝ logPolar p).det| * laplace u (logPolar p) := by
  rw [laplace_logPullback hu, det_fderiv_logPolar, abs_of_pos (Real.exp_pos _)]

end ArithCoh.Archimedean.WentworthCollar

end
