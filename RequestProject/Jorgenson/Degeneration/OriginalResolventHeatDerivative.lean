module
public import RequestProject.Jorgenson.Degeneration.OriginalResolventHeat
public import RequestProject.Jorgenson.Degeneration.SpinHeatSpectralDerivative
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration
open Spin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem originalResolventHeat_hasDerivAt (R : E →L[ℂ] E) (hsa : IsSelfAdjoint R) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (originalResolventHeat R)
      (originalResolventHeat R t - originalResolventHeatForcing R t) t := by
  let K := spectrum ℝ R
  let L : C(K, ℝ) →L[ℝ] (E →L[ℂ] E) := cfcL hsa
  have he {s : ℝ} (hs : 0 < s) :
      L (heatSpectralCurve K s) = originalResolventHeat R s := by
    unfold originalResolventHeat
    rw [cfc_eq_cfcL hsa (heatResolventMultiplier_contDiff hs).continuous.continuousOn]
    congr 1
    ext x
    exact heatSpectralCurve_apply K hs x
  have hg : L (heatInverseSpectralCurve K t) = originalResolventHeatForcing R t := by
    unfold originalResolventHeatForcing
    rw [cfc_eq_cfcL hsa (heatInverseResolventMultiplier_contDiff ht).continuous.continuousOn]
    congr 1
    ext x
    exact heatInverseSpectralCurve_apply K ht x
  have hf : HasFDerivAt (fun v : C(K, ℝ) => L v) L (heatSpectralCurve K t) := L.hasFDerivAt
  have hd : HasDerivAt (fun s => L (heatSpectralCurve K s))
      (L (heatSpectralCurve K t - heatInverseSpectralCurve K t)) t :=
    HasFDerivAt.comp_hasDerivAt (F := C(K, ℝ))
      (E := E →L[ℂ] E) t hf (heatSpectralCurve_hasDerivAt K ht)
  rw [map_sub, he ht, hg] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact (he hs).symm

theorem originalResolventHeat_apply_hasDerivAt (R : E →L[ℂ] E) (hsa : IsSelfAdjoint R)
    {t : ℝ} (ht : 0 < t) (u : E) :
    HasDerivAt (fun s => originalResolventHeat R s u)
      (originalResolventHeat R t u - originalResolventHeatForcing R t u) t := by
  let eval := (ContinuousLinearMap.apply ℂ E u).restrictScalars ℝ
  have hd := eval.hasFDerivAt.comp_hasDerivAt t (originalResolventHeat_hasDerivAt R hsa ht)
  simpa only [eval, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.sub_apply] using hd

end ArithCoh.Jorgenson.Degeneration
