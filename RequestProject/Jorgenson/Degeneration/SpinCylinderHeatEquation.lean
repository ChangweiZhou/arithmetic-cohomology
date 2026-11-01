module
public import RequestProject.Jorgenson.Degeneration.SpinHeatSpectralDerivative
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatGenerator

/-! # Time derivative and original Laplacian heat equation on the cylinder -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeatPositiveTime_hasDerivAt (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cylinderHeatPositiveTime ℓ hℓ)
      (cylinderHeatPositiveTime ℓ hℓ t - cylinderHeatForcing ℓ hℓ t) t := by
  let R := cylinderResolvent ℓ hℓ
  let K := spectrum ℝ R
  have hsa : IsSelfAdjoint R := cylinderResolvent_isSelfAdjoint ℓ hℓ
  let L : C(K, ℝ) →L[ℝ] (CylinderL2 →L[ℂ] CylinderL2) := cfcL hsa
  have he {s : ℝ} (hs : 0 < s) :
      L (heatSpectralCurve K s) = cylinderHeatPositiveTime ℓ hℓ s := by
    unfold cylinderHeatPositiveTime
    rw [cfc_eq_cfcL hsa (heatResolventMultiplier_contDiff hs).continuous.continuousOn]
    congr 1
    ext x
    exact heatSpectralCurve_apply K hs x
  have hg : L (heatInverseSpectralCurve K t) = cylinderHeatForcing ℓ hℓ t := by
    unfold cylinderHeatForcing
    rw [cfc_eq_cfcL hsa (heatInverseResolventMultiplier_contDiff ht).continuous.continuousOn]
    congr 1
    ext x
    exact heatInverseSpectralCurve_apply K ht x
  have hf : HasFDerivAt (fun v : C(K, ℝ) => L v) L (heatSpectralCurve K t) := L.hasFDerivAt
  have hd : HasDerivAt (fun s => L (heatSpectralCurve K s))
      (L (heatSpectralCurve K t - heatInverseSpectralCurve K t)) t :=
    HasFDerivAt.comp_hasDerivAt (F := C(K, ℝ))
      (E := CylinderL2 →L[ℂ] CylinderL2) t hf (heatSpectralCurve_hasDerivAt K ht)
  rw [map_sub, he ht, hg] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact (he hs).symm

theorem cylinderHeatPositiveTime_apply_hasDerivAt (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : CylinderL2) :
    HasDerivAt (fun s => cylinderHeatPositiveTime ℓ hℓ s u)
      (cylinderHeatPositiveTime ℓ hℓ t u - cylinderHeatForcing ℓ hℓ t u) t := by
  let E := (ContinuousLinearMap.apply ℂ CylinderL2 u).restrictScalars ℝ
  have hd := E.hasFDerivAt.comp_hasDerivAt t (cylinderHeatPositiveTime_hasDerivAt ℓ hℓ ht)
  simpa only [E, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.sub_apply] using hd

/-- The produced heat trajectory solves the heat equation for the SAME original closed
cylinder Laplacian, with its actual (not assumed) domain witness. -/
theorem cylinderHeat_original_heatEquation (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : CylinderL2) :
    HasDerivAt (fun s => cylinderHeatPositiveTime ℓ hℓ s u)
      (-(closedCylinderLaplacian ℓ hℓ
        ⟨cylinderHeatPositiveTime ℓ hℓ t u, cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩)) t := by
  rw [cylinderHeat_laplacian_action ℓ hℓ ht u, neg_sub]
  exact cylinderHeatPositiveTime_apply_hasDerivAt ℓ hℓ ht u

end ArithCoh.Jorgenson.Degeneration.Spin
