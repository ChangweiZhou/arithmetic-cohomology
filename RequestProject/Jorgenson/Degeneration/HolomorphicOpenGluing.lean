module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Gluing holomorphic coefficient functions on actual open sets

The extension is a concrete function. Agreement on the overlap proves its
local holomorphy and its equality to each coefficient throughout its domain.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials

def glueFunctions (U : Set ℂ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  by classical exact if z ∈ U then f z else g z

theorem glueFunctions_left {U : Set ℂ} (f g : ℂ → ℂ) {z : ℂ} (hz : z ∈ U) :
    glueFunctions U f g z = f z := by simp only [glueFunctions, if_pos hz]

theorem glueFunctions_right {U V : Set ℂ} (f g : ℂ → ℂ)
    (hmatch : EqOn f g (U ∩ V)) {z : ℂ} (hz : z ∈ V) :
    glueFunctions U f g z = g z := by
  classical
  by_cases hu : z ∈ U
  · rw [glueFunctions_left f g hu]
    exact hmatch ⟨hu, hz⟩
  · simp only [glueFunctions, if_neg hu]

theorem glueFunctions_holomorphic {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    (hmatch : EqOn f g (U ∩ V)) :
    DifferentiableOn ℂ (glueFunctions U f g) (U ∪ V) := by
  intro z hz
  rcases hz with hz | hz
  · have he : glueFunctions U f g =ᶠ[𝓝 z] f := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact glueFunctions_left f g hw
    exact ((hf.differentiableAt (hU.mem_nhds hz)).congr_of_eventuallyEq he).differentiableWithinAt
  · have he : glueFunctions U f g =ᶠ[𝓝 z] g := by
      filter_upwards [hV.mem_nhds hz] with w hw
      exact glueFunctions_right f g hmatch hw
    exact ((hg.differentiableAt (hV.mem_nhds hz)).congr_of_eventuallyEq he).differentiableWithinAt

end ArithCoh.Jorgenson.Degeneration.Differentials
