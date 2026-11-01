module
public import RequestProject.Jorgenson.Degeneration.SurfaceDbarCoefficientLinear

/-! Smoothness and actual Wirtinger differentiation of the ORIGINAL receiving
coefficient, on its genuine open chart target. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Topology
namespace ArithCoh.Jorgenson.Degeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
variable (L : LineAtlas M)
variable (f : complexFibreOpenSmoothLineZeroSubmodule L ⊤) (i : L.ι)

theorem originalLineCoefficient_contDiffOn :
    ContDiffOn ℝ ∞ (complexFibreOriginalLineCoefficient L f i)
      (complexFibreLineFrameTarget L i) := by
  have h := (complexFibreOpenLineZeroRepresentative_spec L ⊤ f i).1
  have h' := h.mono (fun z hz => ⟨hz, mem_univ _⟩)
  exact h'.congr (fun z hz =>
    complexFibreOriginalLineCoefficient_eq_representative L f i hz)

theorem originalLineCoefficient_dbar {z : ℂ}
    (hz : z ∈ complexFibreLineFrameTarget L i) :
    localDbar (complexFibreOriginalLineCoefficient L f i) z =
      complexFibreOriginalLineDbarCoefficient L f i z := by
  rw [complexFibreOriginalLineDbarCoefficient_eq_representative L f i hz]
  have he : complexFibreOriginalLineCoefficient L f i =ᶠ[𝓝 z]
      complexFibreOpenLineZeroRepresentative L ⊤ f i := by
    filter_upwards [(complexFibreLineFrameTarget L i).isOpen.mem_nhds hz] with w hw
    exact complexFibreOriginalLineCoefficient_eq_representative L f i hw
  unfold localDbar
  rw [he.fderiv_eq (𝕜 := ℝ)]
end ArithCoh.Jorgenson.Degeneration
