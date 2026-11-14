module

public import RequestProject.Jorgenson.Degeneration.PlumbingCoreGeodesic
public import RequestProject.Jorgenson.Degeneration.PlumbingTotalFiber

/-! # The actual geodesic core collapses to the node in the total family

In the node coordinates both components of the core have norm sqrt|τ|.
This gives uniform collapse even if the angular parameter varies arbitrarily
with τ. The curve is the original metric core, transported by the proved
fiber homeomorphism, rather than a new model circle.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def totalCorePoint (τ : Parameter) (t : ℝ) : nodeTotalDomain :=
  (neckToNodeFiber τ ⟨corePoint τ t, corePoint_mem τ t⟩).val

theorem totalCorePoint_coordinates (τ : Parameter) (t : ℝ) :
    (totalCorePoint τ t).val = (corePoint τ t, neckSwap τ (corePoint τ t)) := rfl

/-- Exact uniform node-coordinate size of the entire core circle. -/
theorem totalCorePoint_norm (τ : Parameter) (t : ℝ) : ‖(totalCorePoint τ t).val‖ = τ.coreRadius := by
  rw [totalCorePoint_coordinates, Prod.norm_def, corePoint_norm, corePoint_swap_norm, max_self]

theorem coreRadius_tendsto_zero {α : Type*} {F : Filter α} (τ : α → Parameter)
    (hτ : Tendsto (fun a => ‖(τ a).value‖) F (𝓝 0)) :
    Tendsto (fun a => (τ a).coreRadius) F (𝓝 0) := by
  simpa only [Parameter.coreRadius, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hτ

/-- Local collapse holds for every choice of angular parameters, with no
boundedness or convergence requirement on those parameters. -/
theorem totalCorePoint_tendsto {α : Type*} {F : Filter α} (τ : α → Parameter)
    (hτ : Tendsto (fun a => ‖(τ a).value‖) F (𝓝 0)) (t : α → ℝ) :
    Tendsto (fun a => totalCorePoint (τ a) (t a)) F
      (𝓝 (⟨(0, 0), by norm_num [nodeTotalDomain]⟩ : nodeTotalDomain)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [totalCorePoint_norm] using coreRadius_tendsto_zero τ hτ

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The existing geodesic circle in the actual total family. -/
def totalCoreCurve (B : BaseCharts X) (τ : Parameter) (t : ℝ) : TotalSpace B :=
  (fiberTotalHomeomorph B τ (coreCurve B τ t)).val

theorem totalCoreCurve_eq (B : BaseCharts X) (τ : Parameter) (t : ℝ) :
    totalCoreCurve B τ t = totalNeckInclusion B (totalCorePoint τ t) := rfl

/-- The actual geodesic cores of the constructed family vanish at its
actual global node, uniformly in the choice of angular parameter. -/
theorem totalCoreCurve_tendsto_node (B : BaseCharts X) {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun a => ‖(τ a).value‖) F (𝓝 0)) (t : α → ℝ) :
    Tendsto (fun a => totalCoreCurve B (τ a) (t a)) F (𝓝 (centralNode B)) :=
  (totalNeck_openEmbedding B).continuous.continuousAt.tendsto.comp (totalCorePoint_tendsto τ hτ t)

end ArithCoh.Jorgenson.Degeneration.Plumbing
