module

public import RequestProject.Jorgenson.Surface.AtlasPort.ChartJacobian
public import RequestProject.Jorgenson.Surface.AtlasPort.SmoothAreaDensity
public import RequestProject.Jorgenson.Surface.AtlasPort.OriginalPatchEnergy

/-!
# Coordinate-independent integrals of the actual line and dbar energies

The original descent section and its literal global dbar satisfy the
coefficient laws below. Combining the constructed metric/density with the
proved real Jacobian gives equality of their energy integrals on every
measurable subset of a genuine overlap.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory


namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem complexFibreOriginalLineCoefficient_transition
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreOriginalLineCoefficient 𝔛 f i z =
      complexFibreLineFrameCoefficient 𝔛 i j z *
        complexFibreOriginalLineCoefficient 𝔛 f j
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z) := by
  classical
  have hi : z ∈ (complexFibreLineFrameChart 𝔛 i).target := hz.1
  have hpj : (complexFibreLineFrameChart 𝔛 i).symm z ∈
      (complexFibreLineFrameChart 𝔛 j).source := hz.2
  have ht : ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) z ∈
      (complexFibreLineFrameChart 𝔛 j).target :=
    (complexFibreLineFrameChart 𝔛 j).map_source hpj
  rw [complexFibreOriginalLineCoefficient, dif_pos hi,
    complexFibreOriginalLineCoefficient, dif_pos ht]
  exact f.property.2 i j z
    ⟨⟨hz.1, mem_univ _⟩, ⟨hz.2, mem_univ _⟩⟩

theorem complexFibreOriginalLineDbarCoefficient_transition
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreOriginalLineDbarCoefficient 𝔛 f i z =
      complexFibreLineFrameCoefficient 𝔛 i j z *
        (complexFibreOriginalLineDbarCoefficient 𝔛 f j
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z) *
          star (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z)) := by
  classical
  let φ := complexFibreLineFrameChart 𝔛
  let T := (φ i).symm.trans (φ j)
  let δ := complexFibreOpenLineDbar 𝔛 ⊤ f
  have hi : z ∈ (φ i).target := hz.1
  have ht : T z ∈ (φ j).target := (φ j).map_source hz.2
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hi,
    complexFibreOriginalLineDbarCoefficient, dif_pos ht]
  have hform := δ.property.2.2 i j z
    ⟨⟨hz.1, mem_univ _⟩, ⟨hz.2, mem_univ _⟩⟩
  have h := congrArg (fun F : ℂ →L[ℝ] ℂ => F 1) hform
  change δ.val i ⟨z, hz.1, mem_univ _⟩ 1 =
    complexFibreLineFrameCoefficient 𝔛 i j z *
      (δ.val j ⟨T z, ht, mem_univ _⟩ ((fderiv ℝ T z) 1)) at h
  rw [(complexFibreFrameTransition_hasDerivAt 𝔛 i j hz).complexToReal_fderiv.fderiv] at h
  change δ.val i ⟨z, hz.1, mem_univ _⟩ 1 =
    complexFibreLineFrameCoefficient 𝔛 i j z *
      (δ.val j ⟨T z, ht, mem_univ _⟩ (deriv T z * 1)) at h
  rw [δ.property.2.1 j ⟨T z, ht, mem_univ _⟩ (deriv T z) 1] at h
  simpa only [mul_comm (star (deriv T z))] using h

def complexFibreLineScalarEnergyDensity
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) : ℝ :=
  A.weight i z * (H.weight i z *
    Complex.normSq (complexFibreOriginalLineCoefficient 𝔛 f i z))

def complexFibreLineDbarEnergyDensity
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) : ℝ :=
  H.weight i z * Complex.normSq
    (complexFibreOriginalLineDbarCoefficient 𝔛 f i z)

theorem complexFibreLineScalarEnergyDensity_transition
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreLineScalarEnergyDensity 𝔛 A H f i z =
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
        complexFibreLineScalarEnergyDensity 𝔛 A H f j
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z) := by
  unfold complexFibreLineScalarEnergyDensity
  rw [complexFibreOriginalLineCoefficient_transition 𝔛 f i j hz]
  exact complexFibreLineArea_density_invariant 𝔛 A H i j hz _

theorem complexFibreLineDbarEnergyDensity_transition
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreLineDbarEnergyDensity 𝔛 H f i z =
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
        complexFibreLineDbarEnergyDensity 𝔛 H f j
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z) := by
  unfold complexFibreLineDbarEnergyDensity
  rw [complexFibreOriginalLineDbarCoefficient_transition 𝔛 f i j hz]
  exact complexFibreLineDbar_density_invariant 𝔛 H i j hz _

theorem complexFibreLineScalarEnergy_integral_change_chart
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    (∫ z in s, complexFibreLineScalarEnergyDensity 𝔛 A H f i z) =
      ∫ z in ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) '' s,
          complexFibreLineScalarEnergyDensity 𝔛 A H f j z := by
  rw [complexFibreFrameTransition_integral_image 𝔛 i j s hs hsub]
  apply setIntegral_congr_fun hs
  intro z hz
  exact complexFibreLineScalarEnergyDensity_transition 𝔛 A H f i j (hsub hz)

theorem complexFibreLineDbarEnergy_integral_change_chart
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    (∫ z in s, complexFibreLineDbarEnergyDensity 𝔛 H f i z) =
      ∫ z in ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) '' s,
          complexFibreLineDbarEnergyDensity 𝔛 H f j z := by
  rw [complexFibreFrameTransition_integral_image 𝔛 i j s hs hsub]
  apply setIntegral_congr_fun hs
  intro z hz
  exact complexFibreLineDbarEnergyDensity_transition 𝔛 H f i j (hsub hz)

end ArithCoh.Archimedean.AtlasPort