module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatEquation
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatSemigroup
public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalAction

/-! # Actual heat trajectories in the geometric spin mass measure -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

def physicalCylinderHeat (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) :
    PhysicalCylinderL2 →L[ℂ] PhysicalCylinderL2 :=
  physicalSpinUnitary.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((cylinderHeat ℓ hℓ t).comp physicalSpinUnitary.toLinearIsometry.toContinuousLinearMap)

theorem physicalCylinderHeat_apply (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (u : PhysicalCylinderL2) :
    physicalCylinderHeat ℓ hℓ t u =
      physicalSpinUnitary.symm (cylinderHeat ℓ hℓ t (physicalSpinUnitary u)) := rfl

theorem physicalCylinderHeat_normalize (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ)
    (u : PhysicalCylinderL2) :
    physicalSpinUnitary (physicalCylinderHeat ℓ hℓ t u) =
      cylinderHeat ℓ hℓ t (physicalSpinUnitary u) := by
  rw [physicalCylinderHeat_apply, LinearIsometryEquiv.apply_symm_apply]

theorem physicalCylinderHeat_zero (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    physicalCylinderHeat ℓ hℓ 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  simp [physicalCylinderHeat_apply, cylinderHeat_zero]

theorem physicalCylinderHeat_add (ℓ : ℝ) (hℓ : ℓ ≠ 0) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    physicalCylinderHeat ℓ hℓ (s + t) =
      physicalCylinderHeat ℓ hℓ s * physicalCylinderHeat ℓ hℓ t := by
  apply ContinuousLinearMap.ext
  intro u
  apply physicalSpinUnitary.injective
  simp only [ContinuousLinearMap.mul_apply, physicalCylinderHeat_normalize,
    cylinderHeat_add ℓ hℓ hs ht]

theorem physicalCylinderHeat_contracts (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) (u : PhysicalCylinderL2) :
    ‖physicalCylinderHeat ℓ hℓ t u‖ ≤ ‖u‖ := by
  rw [← physicalSpinUnitary.norm_map (physicalCylinderHeat ℓ hℓ t u),
    physicalCylinderHeat_normalize, ← physicalSpinUnitary.norm_map u]
  calc
    ‖cylinderHeat ℓ hℓ t (physicalSpinUnitary u)‖ ≤
        ‖cylinderHeat ℓ hℓ t‖ * ‖physicalSpinUnitary u‖ := (cylinderHeat ℓ hℓ t).le_opNorm _
    _ ≤ 1 * ‖physicalSpinUnitary u‖ :=
      mul_le_mul_of_nonneg_right (cylinderHeat_norm_le ℓ hℓ ht) (norm_nonneg _)
    _ = _ := one_mul _

theorem physicalCylinderHeat_initial (ℓ : ℝ) (hℓ : ℓ ≠ 0) (u : PhysicalCylinderL2) :
    Tendsto (fun t => physicalCylinderHeat ℓ hℓ t u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  have h := physicalSpinUnitary.symm.continuous.continuousAt.tendsto.comp
    (cylinderHeat_initial ℓ hℓ (physicalSpinUnitary u))
  simpa only [LinearIsometryEquiv.symm_apply_apply, Function.comp_def,
    physicalCylinderHeat_apply] using h

theorem physicalCylinderHeat_mem_domain (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ}
    (ht : 0 < t) (u : PhysicalCylinderL2) :
    physicalCylinderHeat ℓ hℓ t u ∈ (physicalCylinderLaplacian ℓ hℓ).domain := by
  rw [physicalCylinderLaplacian_domain_iff, physicalCylinderHeat_normalize]
  simpa only [cylinderHeat, if_neg ht.ne'] using
    cylinderHeat_mem_laplacianDomain ℓ hℓ ht (physicalSpinUnitary u)

end ArithCoh.Jorgenson.Degeneration.Spin
