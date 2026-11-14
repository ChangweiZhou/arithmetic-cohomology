module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCutoffCommutator
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSourceDerivativeSquare
public import RequestProject.Jorgenson.Degeneration.SpinRadialRealCutoffDerivative

/-! The genuine heat cutoff commutator is a bounded operator, and restricting
its source to a finite collar strip gives a finite basis-square sum. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

def cylinderHeatCutoffError (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (φ : RadialTest) : CylinderL2 →L[ℂ] CylinderL2 :=
  -((cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))).comp
      (cylinderRadialHeatDerivative ℓ hℓ ht) +
    (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))).comp
      (cylinderRadialHeatDerivative ℓ hℓ ht)) -
    (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))).comp
      (cylinderHeatPositiveTime ℓ hℓ t)

theorem cylinderHeatCutoffError_original_commutator (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (u : CylinderL2) :
    ∃ hc : cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
        (cylinderHeatPositiveTime ℓ hℓ t u) ∈ (closedCylinderLaplacian ℓ hℓ).domain,
      closedCylinderLaplacian ℓ hℓ
        ⟨cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
          (cylinderHeatPositiveTime ℓ hℓ t u),hc⟩ -
      cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
        (closedCylinderLaplacian ℓ hℓ
          ⟨cylinderHeatPositiveTime ℓ hℓ t u,cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩) =
      cylinderHeatCutoffError ℓ hℓ ht φ u := by
  obtain ⟨hc,he⟩ := cylinderHeat_cutoff_commutator ℓ hℓ ht φ hφ
    (radialTestDerivative_real φ hφ) u
  refine ⟨hc,?_⟩
  rw [he]
  simp only [cylinderHeatCutoffError,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply]
  abel

theorem cylinderHeatCutoffError_source_basis_summable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest) {W c e : ℝ} (hW : 0 ≤ W)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ CylinderL2) :
    Summable (fun i => ‖cylinderHeatCutoffError ℓ hℓ ht φ
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (b i))‖ ^ 2) := by
  let P := cylinderIndicatorProjection (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e)
  let x := fun i => cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
    (cylinderRadialHeatDerivative ℓ hℓ ht (P (b i)))
  let y := fun i => cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))
    (cylinderHeatPositiveTime ℓ hℓ t (P (b i)))
  have hx := (ArithCoh.Archimedean.summable_norm_sq_continuousLinearMap_apply
    (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)))
    (fun i => cylinderRadialHeatDerivative ℓ hℓ ht (P (b i)))
    (cylinderSourceRadialDerivative_basis_summable ℓ hℓ ht hW hB b)).1
  have hy := (ArithCoh.Archimedean.summable_norm_sq_continuousLinearMap_apply
    (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ))))
    (fun i => cylinderHeatPositiveTime ℓ hℓ t (P (b i)))
    (cylinderSourceHeat_basis_summable ℓ hℓ ht hW hB b)).1
  have hb (i : ι) : ‖-(x i + x i) - y i‖ ^ 2 ≤ 8 * ‖x i‖ ^ 2 + 2 * ‖y i‖ ^ 2 := by
    have h1 := norm_sub_le (-(x i + x i)) (y i)
    rw [norm_neg] at h1
    have h2 := norm_add_le (x i) (x i)
    have h0 := norm_nonneg (-(x i + x i) - y i)
    nlinarith [sq_nonneg (2 * ‖x i‖ - ‖y i‖)]
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖-(x i + x i) - y i‖) hb
    ((hx.mul_left 8).add (hy.mul_left 2))
  simpa only [cylinderHeatCutoffError,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply] using hs

end ArithCoh.Jorgenson.Degeneration.Spin
