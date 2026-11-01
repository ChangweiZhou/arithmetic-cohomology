module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalHeat

/-! # Heat equation in the original metric-weighted spin space -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem physicalCylinderHeat_laplacian_action (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ}
    (ht : 0 < t) (u : PhysicalCylinderL2) :
    physicalCylinderLaplacian ℓ hℓ
      ⟨physicalCylinderHeat ℓ hℓ t u, physicalCylinderHeat_mem_domain ℓ hℓ ht u⟩ =
      physicalSpinUnitary.symm
        (cylinderHeatForcing ℓ hℓ t (physicalSpinUnitary u) -
          cylinderHeatPositiveTime ℓ hℓ t (physicalSpinUnitary u)) := by
  apply physicalSpinUnitary.injective
  rw [physicalCylinderLaplacian_normalize, LinearIsometryEquiv.apply_symm_apply]
  have he : normalizePhysicalDomain ℓ hℓ
      ⟨physicalCylinderHeat ℓ hℓ t u, physicalCylinderHeat_mem_domain ℓ hℓ ht u⟩ =
      ⟨cylinderHeatPositiveTime ℓ hℓ t (physicalSpinUnitary u),
        cylinderHeat_mem_laplacianDomain ℓ hℓ ht (physicalSpinUnitary u)⟩ := by
    apply Subtype.ext
    simpa only [normalizePhysicalDomain, physicalCylinderHeat_normalize,
      cylinderHeat, if_neg ht.ne']
  rw [he, cylinderHeat_laplacian_action ℓ hℓ ht]

/-- The actual metric-weighted geometric spin heat trajectory solves the equation
for the original physical Laplacian, including its actual domain witness. -/
theorem physicalCylinderHeat_original_heatEquation (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : PhysicalCylinderL2) :
    HasDerivAt (fun s => physicalCylinderHeat ℓ hℓ s u)
      (-(physicalCylinderLaplacian ℓ hℓ
        ⟨physicalCylinderHeat ℓ hℓ t u, physicalCylinderHeat_mem_domain ℓ hℓ ht u⟩)) t := by
  let U := physicalSpinUnitary.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hf : HasFDerivAt (fun v : CylinderL2 => U v) U
      (cylinderHeatPositiveTime ℓ hℓ t (physicalSpinUnitary u)) := U.hasFDerivAt
  have hd := HasFDerivAt.comp_hasDerivAt (F := CylinderL2) (E := PhysicalCylinderL2) t hf
    (cylinderHeatPositiveTime_apply_hasDerivAt ℓ hℓ ht (physicalSpinUnitary u))
  have hv : U (cylinderHeatPositiveTime ℓ hℓ t (physicalSpinUnitary u) -
      cylinderHeatForcing ℓ hℓ t (physicalSpinUnitary u)) =
      -(physicalCylinderLaplacian ℓ hℓ
        ⟨physicalCylinderHeat ℓ hℓ t u, physicalCylinderHeat_mem_domain ℓ hℓ ht u⟩) := by
    rw [physicalCylinderHeat_laplacian_action ℓ hℓ ht]
    change physicalSpinUnitary.symm (_ - _) = -physicalSpinUnitary.symm (_ - _)
    rw [← map_neg, neg_sub]
  rw [hv] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  have hsp : 0 < s := hs
  simp only [physicalCylinderHeat_apply, cylinderHeat, if_neg hsp.ne']
  rfl

end ArithCoh.Jorgenson.Degeneration.Spin
