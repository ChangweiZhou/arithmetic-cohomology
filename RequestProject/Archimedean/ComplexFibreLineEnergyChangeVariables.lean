module

public import RequestProject.Archimedean.ComplexFibreChartJacobian
public import RequestProject.Archimedean.ComplexFibreSmoothAreaDensity
public import RequestProject.Archimedean.ComplexFibreOriginalLineCoefficientCore

/-!
# Coordinate-independent integrals of the actual line and dbar energies

The original descent section and its literal global dbar satisfy the
coefficient laws below. Combining the constructed metric/density with the
proved real Jacobian gives equality of their energy integrals on every
measurable subset of a genuine overlap.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineEnergyChangeVariablesPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem complexFibreOriginalLineCoefficient_transition
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreOriginalLineCoefficient C σ hSmooth L f i z =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        complexFibreOriginalLineCoefficient C σ hSmooth L f j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  classical
  have hi : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target := hz.1
  have hpj : (complexFibreLineFrameChart C σ hSmooth L i).symm z ∈
      (complexFibreLineFrameChart C σ hSmooth L j).source := hz.2
  have ht : ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) z ∈
      (complexFibreLineFrameChart C σ hSmooth L j).target :=
    (complexFibreLineFrameChart C σ hSmooth L j).map_source hpj
  rw [complexFibreOriginalLineCoefficient, dif_pos hi,
    complexFibreOriginalLineCoefficient, dif_pos ht]
  exact f.property.2 i j z
    ⟨⟨hz.1, mem_univ _⟩, ⟨hz.2, mem_univ _⟩⟩

theorem complexFibreOriginalLineDbarCoefficient_transition
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreOriginalLineDbarCoefficient C σ hSmooth L f i z =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        (complexFibreOriginalLineDbarCoefficient C σ hSmooth L f j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) *
          star (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z)) := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let T := (φ i).symm.trans (φ j)
  let δ := complexFibreOpenLineDbar C σ hSmooth L ⊤ f
  have hi : z ∈ (φ i).target := hz.1
  have ht : T z ∈ (φ j).target := (φ j).map_source hz.2
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hi,
    complexFibreOriginalLineDbarCoefficient, dif_pos ht]
  have hform := δ.property.2.2 i j z
    ⟨⟨hz.1, mem_univ _⟩, ⟨hz.2, mem_univ _⟩⟩
  have h := congrArg (fun F : ℂ →L[ℝ] ℂ => F 1) hform
  change δ.val i ⟨z, hz.1, mem_univ _⟩ 1 =
    complexFibreLineFrameCoefficient C σ hSmooth L i j z *
      (δ.val j ⟨T z, ht, mem_univ _⟩ ((fderiv ℝ T z) 1)) at h
  rw [(complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j hz).complexToReal_fderiv.fderiv] at h
  change δ.val i ⟨z, hz.1, mem_univ _⟩ 1 =
    complexFibreLineFrameCoefficient C σ hSmooth L i j z *
      (δ.val j ⟨T z, ht, mem_univ _⟩ (deriv T z * 1)) at h
  rw [δ.property.2.1 j ⟨T z, ht, mem_univ _⟩ (deriv T z) 1] at h
  simpa only [mul_comm (star (deriv T z))] using h

def complexFibreLineScalarEnergyDensity
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℝ :=
  A.weight i z * (H.weight i z *
    Complex.normSq (complexFibreOriginalLineCoefficient C σ hSmooth L f i z))

def complexFibreLineDbarEnergyDensity
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℝ :=
  H.weight i z * Complex.normSq
    (complexFibreOriginalLineDbarCoefficient C σ hSmooth L f i z)

theorem complexFibreLineScalarEnergyDensity_transition
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreLineScalarEnergyDensity C σ hSmooth L A H f i z =
      Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) *
        complexFibreLineScalarEnergyDensity C σ hSmooth L A H f j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  unfold complexFibreLineScalarEnergyDensity
  rw [complexFibreOriginalLineCoefficient_transition C σ hSmooth L f i j hz]
  exact complexFibreLineArea_density_invariant C σ hSmooth L A H i j hz _

theorem complexFibreLineDbarEnergyDensity_transition
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreLineDbarEnergyDensity C σ hSmooth L H f i z =
      Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) *
        complexFibreLineDbarEnergyDensity C σ hSmooth L H f j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  unfold complexFibreLineDbarEnergyDensity
  rw [complexFibreOriginalLineDbarCoefficient_transition C σ hSmooth L f i j hz]
  exact complexFibreLineDbar_density_invariant C σ hSmooth L H i j hz _

theorem complexFibreLineScalarEnergy_integral_change_chart
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    (∫ z in s, complexFibreLineScalarEnergyDensity C σ hSmooth L A H f i z) =
      ∫ z in ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) '' s,
          complexFibreLineScalarEnergyDensity C σ hSmooth L A H f j z := by
  rw [complexFibreFrameTransition_integral_image C σ hSmooth L i j s hs hsub]
  apply setIntegral_congr_fun hs
  intro z hz
  exact complexFibreLineScalarEnergyDensity_transition C σ hSmooth L A H f i j (hsub hz)

theorem complexFibreLineDbarEnergy_integral_change_chart
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    (∫ z in s, complexFibreLineDbarEnergyDensity C σ hSmooth L H f i z) =
      ∫ z in ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) '' s,
          complexFibreLineDbarEnergyDensity C σ hSmooth L H f j z := by
  rw [complexFibreFrameTransition_integral_image C σ hSmooth L i j s hs hsub]
  apply setIntegral_congr_fun hs
  intro z hz
  exact complexFibreLineDbarEnergyDensity_transition C σ hSmooth L H f i j (hsub hz)

end ArithCoh.Archimedean
