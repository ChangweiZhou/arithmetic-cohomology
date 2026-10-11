module

public import RequestProject.Archimedean.WentworthDiskModeCartesian
public import RequestProject.Archimedean.WentworthLogPolarDifferential
public import RequestProject.Archimedean.WentworthCollarExteriorGreen

set_option autoImplicit false

/-! Exact geometric boundary values and radial derivatives of the real disk modes. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle Filter
open scoped Topology

/-- The Cartesian circle point is the same complex point as the genuine first Fourier mode. -/
theorem complexCoordinate_roundPoint (r θ : ℝ) :
    complexCoordinate (r * Real.cos θ, r * Real.sin θ) =
      (r : ℂ) * fourier 1 (θ : Angle) := by
  rw [fourier_angle]
  simp only [Int.cast_one, mul_one]
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  change Complex.equivRealProdCLM.symm (r * Real.cos θ, r * Real.sin θ) = _
  rw [Complex.equivRealProdCLM_symm_apply]
  change ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I = _
  push_cast
  ring

theorem complexCoordinate_logPolar (t θ : ℝ) :
    complexCoordinate (logPolar (t, θ)) = (Real.exp t : ℂ) * fourier 1 (θ : Angle) :=
  complexCoordinate_roundPoint (Real.exp t) θ

/-- Actual Cartesian disk mode component restricted to its boundary. -/
theorem diskModePart_boundary (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b θ : ℝ) :
    logPullback (diskModePart L n (Real.exp b)) (b, θ) = L (fourier n (θ : Angle)) := by
  change L (diskMode n (Real.exp b) (complexCoordinate (logPolar (b, θ)))) = _
  rw [complexCoordinate_logPolar, diskMode_boundary n (Real.exp b) (Real.exp_ne_zero b)]

/-- The original field's actual radial derivative is the expected signed-frequency derivative. -/
theorem diskModePart_radial_hasDerivAt (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (ε : ℝ) (hε : 0 < ε) (θ : ℝ) :
    HasDerivAt (fun r : ℝ => logPullback (diskModePart L n ε) (Real.log r, θ))
      (frequency n / ε * L (fourier n (θ : Angle))) ε := by
  have hd := L.hasFDerivAt.comp_hasDerivAt ε
    (diskMode_outward_derivative n ε (ne_of_gt hε) (θ : Angle))
  have he : (fun r : ℝ => logPullback (diskModePart L n ε) (Real.log r, θ)) =ᶠ[𝓝 ε]
      (fun r : ℝ => L (diskMode n ε ((r : ℂ) * fourier 1 (θ : Angle)))) := by
    filter_upwards [eventually_gt_nhds hε] with r hr
    change L (diskMode n ε (complexCoordinate (logPolar (Real.log r, θ)))) = _
    rw [complexCoordinate_logPolar, Real.exp_log hr]
  simpa only [map_smul, smul_eq_mul] using hd.congr_of_eventuallyEq he

/-- Exterior orientation is negative of the disk's actual radial normal derivative. -/
theorem innerNormal_diskModePart (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (ε : ℝ) (hε : 0 < ε) (θ : ℝ) :
    innerNormal (logPullback (diskModePart L n ε)) ε θ =
      -(frequency n / ε * L (fourier n (θ : Angle))) := by
  rw [innerNormal, (diskModePart_radial_hasDerivAt L n ε hε θ).deriv]

end ArithCoh.Archimedean.WentworthCollar
end
