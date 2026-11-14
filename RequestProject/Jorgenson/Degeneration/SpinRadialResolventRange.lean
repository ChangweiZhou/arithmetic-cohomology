module

public import RequestProject.Jorgenson.Degeneration.SpinRadialWeakResolvent

/-! # The dense range of the actual radial spin resolvent and its inverse graph

Injectivity and self-adjointness of the constructed bounded resolvent imply
dense range. The graph parametrization (Rf, f-Rf) defines the corresponding
unbounded radial Laplacian without assuming a domain or an inverse map.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "R" => weakResolvent ℓ k hℓ

theorem weakResolvent_denseRange : DenseRange R := by
  have hk : (R).ker = ⊥ := LinearMap.ker_eq_bot.mpr (weakResolvent_injective ℓ k hℓ)
  have hc := (R).orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top, (weakResolvent_isSelfAdjoint ℓ k hℓ).adjoint_eq] at hc
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hc.symm

def laplacianParametrization : RadialL2 →ₗ[ℂ] RadialL2 × RadialL2 :=
  (R).toLinearMap.prod (LinearMap.id - (R).toLinearMap)

def laplacianRelation : Submodule ℂ (RadialL2 × RadialL2) :=
  LinearMap.range (laplacianParametrization ℓ k hℓ)

theorem laplacianRelation_zero (p : RadialL2 × RadialL2)
    (hp : p ∈ laplacianRelation ℓ k hℓ) (h0 : p.1 = 0) : p.2 = 0 := by
  rcases hp with ⟨f, rfl⟩
  change R f = 0 at h0
  have hf : f = 0 := (weakResolvent_injective ℓ k hℓ) (by simpa using h0)
  subst f
  simp [laplacianParametrization]

/-- Radial operator with domain and action constructed from the genuine resolvent. -/
def closedRadialLaplacian : RadialL2 →ₗ.[ℂ] RadialL2 :=
  (laplacianRelation ℓ k hℓ).toLinearPMap

theorem closedRadialLaplacian_graph :
    (closedRadialLaplacian ℓ k hℓ).graph = laplacianRelation ℓ k hℓ :=
  Submodule.toLinearPMap_graph_eq _ (laplacianRelation_zero ℓ k hℓ)

theorem closedRadialLaplacian_forcing (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    ∃ f : RadialL2, R f = (u : RadialL2) ∧ closedRadialLaplacian ℓ k hℓ u = f - R f := by
  have hu := (closedRadialLaplacian ℓ k hℓ).mem_graph u
  rw [closedRadialLaplacian_graph] at hu
  rcases hu with ⟨f, hf⟩
  exact ⟨f, congrArg Prod.fst hf, (congrArg Prod.snd hf).symm⟩

end ArithCoh.Jorgenson.Degeneration.Spin
