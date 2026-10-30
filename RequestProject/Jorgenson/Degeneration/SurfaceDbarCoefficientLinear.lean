module
public import RequestProject.Jorgenson.Surface.AtlasPort.OriginalPatchEnergy

/-! The ORIGINAL receiving dbar coefficient is a literal complex-linear
map on the original global smooth sections, including its zero extension. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace ArithCoh.Jorgenson.Degeneration
open ArithCoh.Archimedean.AtlasPort
variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
variable (L : LineAtlas M)

def originalDbarCoefficientLinear (i : L.ι) (z : ℂ) :
    complexFibreOpenSmoothLineZeroSubmodule L ⊤ →ₗ[ℂ] ℂ where
  toFun f := complexFibreOriginalLineDbarCoefficient L f i z
  map_add' f g := by
    classical
    by_cases hz : z ∈ (complexFibreLineFrameChart L i).target
    · simp only [complexFibreOriginalLineDbarCoefficient,dif_pos hz,map_add]
      rfl
    · simp only [complexFibreOriginalLineDbarCoefficient,dif_neg hz,zero_add]
  map_smul' c f := by
    classical
    by_cases hz : z ∈ (complexFibreLineFrameChart L i).target
    · simp only [complexFibreOriginalLineDbarCoefficient,dif_pos hz,map_smul]
      rfl
    · simp only [complexFibreOriginalLineDbarCoefficient,dif_neg hz,smul_zero]

def originalLineCoefficientLinear (i : L.ι) (z : ℂ) :
    complexFibreOpenSmoothLineZeroSubmodule L ⊤ →ₗ[ℂ] ℂ where
  toFun f := complexFibreOriginalLineCoefficient L f i z
  map_add' f g := by
    classical
    by_cases hz : z ∈ (complexFibreLineFrameChart L i).target
    · simp only [complexFibreOriginalLineCoefficient,dif_pos hz]
      rfl
    · simp only [complexFibreOriginalLineCoefficient,dif_neg hz,zero_add]
  map_smul' c f := by
    classical
    by_cases hz : z ∈ (complexFibreLineFrameChart L i).target
    · simp only [complexFibreOriginalLineCoefficient,dif_pos hz]
      rfl
    · simp only [complexFibreOriginalLineCoefficient,dif_neg hz,smul_zero]

end ArithCoh.Jorgenson.Degeneration
