module

public import RequestProject.Archimedean.ThetaFamily.LocallyConstantOpenScalar
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Archimedean.ThetaFamily

theorem openScalarExtension_analyticOnNhd (U : Set ℂ) (hU : IsOpen U)
    (u : U → ℂ) (hu : IsLocallyConstant u) :
    AnalyticOnNhd ℂ (openScalarExtension U u) U := by
  intro z hz
  obtain ⟨V, hV, hzV, hc⟩ := hu.exists_open ⟨z, hz⟩
  have he : (fun _ : ℂ => u ⟨z, hz⟩) =ᶠ[𝓝 z] openScalarExtension U u := by
    apply Filter.eventually_of_mem
      ((hU.isOpenMap_subtype_val V hV).mem_nhds ⟨⟨z, hz⟩, hzV, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact ((openScalarExtension_apply U u y).trans (hc y hy)).symm
  exact analyticAt_const.congr he

end ArithCoh.Archimedean.ThetaFamily
