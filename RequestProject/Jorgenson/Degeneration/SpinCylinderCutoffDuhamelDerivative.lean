module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatLaplacianCommutation
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCutoffErrorSquare

/-! Variation-of-constants derivative for the SAME original cylinder cutoff heat. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeat_cutoff_duhamel_hasDerivAt (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    (t s : ℝ) (hs : 0 < s) (hst : s < t) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (u : CylinderL2) :
    HasDerivAt (fun r => cylinderHeatPositiveTime ℓ hℓ (t - r)
      (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
        (cylinderHeatPositiveTime ℓ hℓ r u)))
      (cylinderHeatPositiveTime ℓ hℓ (t - s) (cylinderHeatCutoffError ℓ hℓ hs φ u)) s := by
  have hq : 0 < t - s := sub_pos.mpr hst
  let M := cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
  let v := cylinderHeatPositiveTime ℓ hℓ s u
  let Lv := closedCylinderLaplacian ℓ hℓ ⟨v,cylinderHeat_mem_laplacianDomain ℓ hℓ hs u⟩
  obtain ⟨hc,he⟩ := cylinderHeatCutoffError_original_commutator ℓ hℓ hs φ hφ u
  let mv : (closedCylinderLaplacian ℓ hℓ).domain := ⟨M v,hc⟩
  have hcomm := cylinderHeat_laplacian_commutes ℓ hℓ hq mv
  rw [cylinderHeat_laplacian_action ℓ hℓ hq] at hcomm
  have hG := (cylinderHeatPositiveTime_hasDerivAt ℓ hℓ hq).scomp s
    ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  let J := ContinuousLinearMap.restrictScalarsL ℂ CylinderL2 CylinderL2 ℝ ℝ
  have hGR := J.hasFDerivAt.comp_hasDerivAt s hG
  have hM := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (cylinderHeat_original_heatEquation ℓ hℓ hs u)
  have hh := hGR.clm_apply hM
  convert hh using 1
  simp only [Function.comp_apply,zero_sub,neg_one_smul]
  change cylinderHeatPositiveTime ℓ hℓ (t - s) (cylinderHeatCutoffError ℓ hℓ hs φ u) =
    -(cylinderHeatPositiveTime ℓ hℓ (t - s) - cylinderHeatForcing ℓ hℓ (t - s)) (M v) +
      cylinderHeatPositiveTime ℓ hℓ (t - s) (M (-Lv))
  rw [ContinuousLinearMap.sub_apply,neg_sub,hcomm,map_neg,map_neg,← sub_eq_add_neg,← map_sub]
  exact congrArg (cylinderHeatPositiveTime ℓ hℓ (t - s)) he.symm

end ArithCoh.Jorgenson.Degeneration.Spin
