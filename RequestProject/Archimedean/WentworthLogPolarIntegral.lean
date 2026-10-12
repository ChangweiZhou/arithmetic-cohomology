module

public import RequestProject.Archimedean.WentworthLogPolarJacobian

set_option autoImplicit false

/-!
# Actual Euclidean area integrals from a logarithmic polar chart

On the open angular strip (-π,π), the actual log-polar map is injective.
Mathlib's proved Jacobian change-of-variables theorem therefore identifies
integrals on every measurable subset with integrals on its genuine Cartesian
image. Energy and the full Green integrand have exactly the required factor.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- One injective angular chart; no seam endpoints are identified inside it. -/
def logPolarStrip : Set Plane := Set.univ ×ˢ Set.Ioo (-Real.pi) Real.pi

/-- Injectivity comes from the actual polar-coordinate homeomorphism and exp. -/
theorem logPolar_injOn_strip : Set.InjOn logPolar logPolarStrip := by
  intro p hp q hq hpq
  have hp' : radialExp p ∈ polarCoord.target := ⟨Real.exp_pos _, hp.2⟩
  have hq' : radialExp q ∈ polarCoord.target := ⟨Real.exp_pos _, hq.2⟩
  have he : radialExp p = radialExp q := polarCoord.symm.injOn hp' hq' hpq
  apply Prod.ext
  · exact Real.exp_injective (congrArg Prod.fst he)
  · change (radialExp p).2 = (radialExp q).2
    exact congrArg (fun z : Plane => z.2) he

/-- Actual Lebesgue area change of variables on an arbitrary measurable subchart. -/
theorem integral_image_logPolar (s : Set Plane) (hs : MeasurableSet s)
    (hstrip : s ⊆ logPolarStrip) (g : Plane → ℝ) :
    (∫ z in logPolar '' s, g z) =
      ∫ p in s, Real.exp (2 * p.1) * g (logPolar p) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f' := fderiv ℝ logPolar) hs
    (fun p _ => (((contDiff_logPolar 1).differentiable (by norm_num)) p).hasFDerivAt.hasFDerivWithinAt)
    (logPolar_injOn_strip.mono hstrip) g
  rw [h]
  apply setIntegral_congr_fun hs
  intro p _
  change |(fderiv ℝ logPolar p).det| * g (logPolar p) = Real.exp (2 * p.1) * g (logPolar p)
  rw [det_fderiv_logPolar, abs_of_pos (Real.exp_pos _)]

/-- The flat-coordinate energy integral equals the actual Cartesian area energy
on the image region; there is no assumed conformal-invariance equation. -/
theorem integral_energy_logPolar {u : Plane → ℝ} (hu : Differentiable ℝ u)
    (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip) :
    (∫ z in logPolar '' s, energy u z) = ∫ p in s, energy (logPullback u) p := by
  rw [integral_image_logPolar s hs hstrip]
  apply setIntegral_congr_fun hs
  intro p _
  change Real.exp (2 * p.1) * energy u (logPolar p) = energy (logPullback u) p
  exact (energy_logPullback hu p).symm

/-- The full actual Green integrand transforms without residual metric factors. -/
theorem integral_green_logPolar {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip) :
    (∫ z in logPolar '' s, energy u z + u z * laplace u z) =
      ∫ p in s, energy (logPullback u) p + logPullback u p * laplace (logPullback u) p := by
  rw [integral_image_logPolar s hs hstrip]
  apply setIntegral_congr_fun hs
  intro p _
  change Real.exp (2 * p.1) * (energy u (logPolar p) + u (logPolar p) * laplace u (logPolar p)) =
    energy (logPullback u) p + logPullback u p * laplace (logPullback u) p
  rw [energy_logPullback (hu.differentiable (by norm_num)), laplace_logPullback hu]
  unfold logPullback
  ring

end ArithCoh.Archimedean.WentworthCollar

end
