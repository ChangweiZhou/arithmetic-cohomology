module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderResolventProperties

/-! # The dense range of the actual cylinder spin resolvent and its inverse graph

Injectivity and self-adjointness of the constructed bounded resolvent imply
dense range. The graph parametrization (Rf, f-Rf) defines the corresponding
unbounded cylinder Laplacian without assuming a domain or an inverse map.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
local notation "R" => cylinderResolvent ℓ hℓ

def cylinder_laplacianParametrization : CylinderL2 →ₗ[ℂ] CylinderL2 × CylinderL2 :=
  (R).toLinearMap.prod (LinearMap.id - (R).toLinearMap)

def cylinder_laplacianRelation : Submodule ℂ (CylinderL2 × CylinderL2) :=
  LinearMap.range (cylinder_laplacianParametrization ℓ hℓ)

theorem cylinder_laplacianRelation_zero (p : CylinderL2 × CylinderL2)
    (hp : p ∈ cylinder_laplacianRelation ℓ hℓ) (h0 : p.1 = 0) : p.2 = 0 := by
  rcases hp with ⟨f, rfl⟩
  change R f = 0 at h0
  have hf : f = 0 := (cylinderResolvent_injective ℓ hℓ) (by simpa using h0)
  subst f
  simp [cylinder_laplacianParametrization]

/-- Radial operator with domain and action constructed from the genuine resolvent. -/
def closedCylinderLaplacian : CylinderL2 →ₗ.[ℂ] CylinderL2 :=
  (cylinder_laplacianRelation ℓ hℓ).toLinearPMap

theorem closedCylinderLaplacian_graph :
    (closedCylinderLaplacian ℓ hℓ).graph = cylinder_laplacianRelation ℓ hℓ :=
  Submodule.toLinearPMap_graph_eq _ (cylinder_laplacianRelation_zero ℓ hℓ)

theorem closedCylinderLaplacian_forcing (u : (closedCylinderLaplacian ℓ hℓ).domain) :
    ∃ f : CylinderL2, R f = (u : CylinderL2) ∧ closedCylinderLaplacian ℓ hℓ u = f - R f := by
  have hu := (closedCylinderLaplacian ℓ hℓ).mem_graph u
  rw [closedCylinderLaplacian_graph] at hu
  rcases hu with ⟨f, hf⟩
  exact ⟨f, congrArg Prod.fst hf, (congrArg Prod.snd hf).symm⟩

end ArithCoh.Jorgenson.Degeneration.Spin
