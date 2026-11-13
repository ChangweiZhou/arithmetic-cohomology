module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-! A locally constant scalar on an actual open set has a smooth zero extension
on that open. No continuity of a function applied to its discrete values is needed. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace ArithCoh.Archimedean.ThetaFamily

def openScalarExtension (U : Set ℂ) (u : U → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ U then u ⟨z, hz⟩ else 0

@[simp] theorem openScalarExtension_apply (U : Set ℂ) (u : U → ℂ)
    (z : U) : openScalarExtension U u z.val = u z := by
  simp only [openScalarExtension, dif_pos z.property]

theorem openScalarExtension_contDiffOn (U : Set ℂ) (hU : IsOpen U)
    (u : U → ℂ) (hu : IsLocallyConstant u) :
    ContDiffOn ℝ ∞ (openScalarExtension U u) U := by
  intro z hz
  obtain ⟨V, hV, hzV, hc⟩ := hu.exists_open ⟨z, hz⟩
  have he : openScalarExtension U u =ᶠ[𝓝 z] (fun _ => u ⟨z, hz⟩) := by
    apply Filter.eventually_of_mem
      ((hU.isOpenMap_subtype_val V hV).mem_nhds ⟨⟨z, hz⟩, hzV, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact (openScalarExtension_apply U u y).trans (hc y hy)
  exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

end ArithCoh.Archimedean.ThetaFamily
