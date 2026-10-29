module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatContinuity
public import RequestProject.Jorgenson.Degeneration.SpinHeatGeneratorMultiplier
public import RequestProject.Jorgenson.Degeneration.SpinCylinderLaplacianDomain

/-! # Actual cylinder heat output lies in the original unbounded Laplacian domain -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

def cylinderHeatForcing (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cfc (p := IsSelfAdjoint) (heatInverseResolventMultiplier t) (cylinderResolvent ℓ hℓ)

theorem cylinderHeat_forcing_operator (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) :
    cylinderResolvent ℓ hℓ * cylinderHeatForcing ℓ hℓ t = cylinderHeatPositiveTime ℓ hℓ t := by
  let R := cylinderResolvent ℓ hℓ
  let g := heatInverseResolventMultiplier t
  have hsa : IsSelfAdjoint R := cylinderResolvent_isSelfAdjoint ℓ hℓ
  have hi := cfc_id' ℝ R hsa
  change R * cfc (p := IsSelfAdjoint) g R = cfc (p := IsSelfAdjoint) (heatResolventMultiplier t) R
  calc
    _ = cfc (p := IsSelfAdjoint) (fun x : ℝ => x) R * cfc (p := IsSelfAdjoint) g R := by rw [hi]
    _ = cfc (p := IsSelfAdjoint) (fun x : ℝ => x * g x) R :=
      (cfc_mul (p := IsSelfAdjoint) (fun x : ℝ => x) g R continuous_id.continuousOn
        (heatInverseResolventMultiplier_contDiff ht).continuous.continuousOn).symm
    _ = _ := by
      have he : (fun x : ℝ => x * g x) = heatResolventMultiplier t :=
        funext (heatInverseResolventMultiplier_cancel t)
      rw [he]

theorem cylinderHeat_forcing_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) (u : CylinderL2) :
    cylinderResolvent ℓ hℓ (cylinderHeatForcing ℓ hℓ t u) = cylinderHeatPositiveTime ℓ hℓ t u :=
  congrArg (fun a : CylinderL2 →L[ℂ] CylinderL2 => a u) (cylinderHeat_forcing_operator ℓ hℓ ht)

theorem cylinderHeat_laplacian_graph (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) (u : CylinderL2) :
    (cylinderHeatPositiveTime ℓ hℓ t u, cylinderHeatForcing ℓ hℓ t u - cylinderHeatPositiveTime ℓ hℓ t u)
      ∈ (closedCylinderLaplacian ℓ hℓ).graph := by
  have h := cylinder_laplacian_resolvent_mem_graph ℓ hℓ (cylinderHeatForcing ℓ hℓ t u)
  rwa [cylinderHeat_forcing_apply ℓ hℓ ht u] at h

theorem cylinderHeat_mem_laplacianDomain (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) (u : CylinderL2) :
    cylinderHeatPositiveTime ℓ hℓ t u ∈ (closedCylinderLaplacian ℓ hℓ).domain :=
  LinearPMap.mem_domain_of_mem_graph (cylinderHeat_laplacian_graph ℓ hℓ ht u)

theorem cylinderHeat_laplacian_action (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) (u : CylinderL2) :
    closedCylinderLaplacian ℓ hℓ
      ⟨cylinderHeatPositiveTime ℓ hℓ t u, cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩ =
        cylinderHeatForcing ℓ hℓ t u - cylinderHeatPositiveTime ℓ hℓ t u := by
  apply (closedCylinderLaplacian ℓ hℓ).mem_graph_snd_inj
    ((closedCylinderLaplacian ℓ hℓ).mem_graph
      ⟨cylinderHeatPositiveTime ℓ hℓ t u, cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩)
    (cylinderHeat_laplacian_graph ℓ hℓ ht u)
  rfl

end ArithCoh.Jorgenson.Degeneration.Spin
