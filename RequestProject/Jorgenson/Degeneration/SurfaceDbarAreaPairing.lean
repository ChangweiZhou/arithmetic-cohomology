module
public import RequestProject.Jorgenson.Degeneration.SurfaceDbarAreaEnergy
public import RequestProject.Jorgenson.Degeneration.SurfaceDbarCoefficientLinear

/-! Polarizing the PRODUCED native energy gives the original complex dbar
pairing pointwise, independent of chart choice. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace ArithCoh.Jorgenson.Degeneration
open ArithCoh.Archimedean.AtlasPort

theorem weightedComplexPolarization (w : ℝ) (a b : ℂ) :
    (((w * Complex.normSq (a+b) - w * Complex.normSq (a-b) : ℝ) : ℂ) +
      ((w * Complex.normSq (a-Complex.I*b) - w * Complex.normSq (a+Complex.I*b) : ℝ) : ℂ) * Complex.I) / 4 =
      (w : ℂ) * (star a * b) := by
  apply Complex.ext <;> simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
variable (L : LineAtlas M) (A : ComplexFibreSmoothAreaDensity L)
  (H : ComplexFibreSmoothLineCoefficientMetric L)
variable (f g : complexFibreOpenSmoothLineZeroSubmodule L ⊤)

def surfaceDbarAreaPairing (p : M) : ℂ :=
  (((surfaceDbarAreaEnergy L A H (f+g) p - surfaceDbarAreaEnergy L A H (f-g) p : ℝ) : ℂ) +
    ((surfaceDbarAreaEnergy L A H (f-Complex.I • g) p -
      surfaceDbarAreaEnergy L A H (f+Complex.I • g) p : ℝ) : ℂ) * Complex.I) / 4

theorem surfaceDbarAreaPairing_chart (i : L.ι) (p : M)
    (hp : p ∈ (complexFibreLineFrameChart L i).source) :
    surfaceDbarAreaPairing L A H f g p =
      ((H.weight i (complexFibreLineFrameChart L i p) /
        A.weight i (complexFibreLineFrameChart L i p) : ℝ) : ℂ) *
      (star (complexFibreOriginalLineDbarCoefficient L f i (complexFibreLineFrameChart L i p)) *
        complexFibreOriginalLineDbarCoefficient L g i (complexFibreLineFrameChart L i p)) := by
  unfold surfaceDbarAreaPairing
  rw [surfaceDbarAreaEnergy_chart L A H (f+g) i p hp,
    surfaceDbarAreaEnergy_chart L A H (f-g) i p hp,
    surfaceDbarAreaEnergy_chart L A H (f-Complex.I • g) i p hp,
    surfaceDbarAreaEnergy_chart L A H (f+Complex.I • g) i p hp]
  let z := complexFibreLineFrameChart L i p
  let w := H.weight i z / A.weight i z
  have he (h : complexFibreOpenSmoothLineZeroSubmodule L ⊤) :
      lineDbarAreaDensity L A H h i z = w * Complex.normSq (originalDbarCoefficientLinear L i z h) := by
    unfold lineDbarAreaDensity complexFibreLineDbarEnergyDensity originalDbarCoefficientLinear
    dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
    dsimp only [w]
    ring
  rw [he (f+g),he (f-g),he (f-Complex.I • g),he (f+Complex.I • g)]
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  exact weightedComplexPolarization w (originalDbarCoefficientLinear L i z f) (originalDbarCoefficientLinear L i z g)

theorem surfaceDbarAreaPairing_continuous : Continuous (surfaceDbarAreaPairing L A H f g) := by
  have h1 := (surfaceDbarAreaEnergy_continuous L A H (f+g)).sub
    (surfaceDbarAreaEnergy_continuous L A H (f-g))
  have h2 := (surfaceDbarAreaEnergy_continuous L A H (f-Complex.I • g)).sub
    (surfaceDbarAreaEnergy_continuous L A H (f+Complex.I • g))
  exact ((Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)).div_const 4

end ArithCoh.Jorgenson.Degeneration
