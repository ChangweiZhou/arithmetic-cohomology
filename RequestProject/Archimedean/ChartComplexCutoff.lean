module

public import RequestProject.Archimedean.ChartCompactTargetCutoff

/-! Complexifying the genuine real partition cutoffs retains their exact
values, supports, and norm bounds. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Distributions

namespace ArithCoh.Archimedean

def postcompComplex {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM ψ

@[simp] theorem postcompComplex_apply {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℝ)) (x : ℂ) :
    postcompComplex ψ x = (ψ x : ℂ) := rfl

theorem postcompComplex_support {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℝ)) :
    tsupport (postcompComplex ψ) ⊆ tsupport ψ :=
  tsupport_comp_subset (map_zero Complex.ofRealCLM) ψ

@[simp] theorem postcompComplex_norm {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℝ)) (x : ℂ) :
    ‖postcompComplex ψ x‖ = ‖ψ x‖ := Complex.norm_real _

theorem postcompComplex_square_support {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℝ)) :
    tsupport (postcompComplex (chartRealCutoffSquare ψ)) ⊆ tsupport ψ :=
  (postcompComplex_support _).trans (chartRealCutoffSquare_support ψ)

end ArithCoh.Archimedean
