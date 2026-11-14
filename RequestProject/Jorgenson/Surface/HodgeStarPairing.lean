module

public import RequestProject.Jorgenson.Surface.HodgeStarMaps
public import RequestProject.Jorgenson.Surface.AtlasPort.SupportedChartTestFormPairing
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestLinePairing
public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionChartReconstruction
public import RequestProject.Archimedean.ChartSmoothCoefficientAdjoint
public import RequestProject.Archimedean.ChartScalarAdjointCovariance

/-!
# Integration by parts for the Hodge star

For smooth sections `f` (metric `A, H₁`) and `s` (metric `A, H₂`), `H₂ A H₁ = 1`, on a spin line
atlas:

  `⟪∂̄ f, ⋆⁻¹ s⟫_{H₁} = -⟪f, ⋆ (∂̄ s)⟫_{A, H₁}`

(`smooth_ibp`), where `⋆⁻¹ s = A H₂ conj s` and `⋆ (∂̄ s) = H₂ conj (∂̄ s)`. In a chart this is
`∫ conj(∂̄ c) conj s = -∫ conj c conj (∂̄ s)` for a compactly supported chart test `c`
(`chartSmoothCoefficient_dbar_formalAdjoint` with the Wirtinger conjugation identity); the
global identity follows from the partition decomposition of `f` into chart tests and the
single-chart collapse of the integrated pairings.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff Distributions Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

theorem top_source_of {i j : 𝔛.ι} {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    z ∈ ((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 ⊤ j)).source :=
  ⟨⟨hz.1, mem_univ _⟩, ⟨hz.2, mem_univ _⟩⟩

/-- Transformation law of the zero-extended coefficient of a general smooth form. -/
theorem formCoeff_transition (fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (i j : 𝔛.ι)
    {z : ℂ} (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreOriginalFormCoefficient 𝔛 fm i z =
      complexFibreLineFrameCoefficient 𝔛 i j z *
        (complexFibreOriginalFormCoefficient 𝔛 fm j
          (((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z) *
          star (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z)) := by
  classical
  have ht : ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z ∈
      (complexFibreLineFrameChart 𝔛 j).target := (complexFibreLineFrameChart 𝔛 j).map_source hz.2
  have hi : z ∈ (complexFibreLineFrameChart 𝔛 i).target := hz.1
  rw [complexFibreOriginalFormCoefficient, dif_pos hi, complexFibreOriginalFormCoefficient,
    dif_pos ht, form_transition fm i j (top_source_of hz), mul_comm (star (deriv _ z))]
  rfl

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H H₁ H₂ : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The general form pairing with the derivative of a chart test on the left. -/
theorem formPairing_globalChartTestSection_dbar_left (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) (η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFormPairing 𝔛 P H
      (complexFibreOpenLineDbar 𝔛 ⊤ (complexFibreGlobalChartTestSection 𝔛 j u)) η =
      ∫ z : ℂ, (H.weight j z : ℂ) * star (chartDbar (complexFibreLineFrameTarget 𝔛 j) u z) *
        complexFibreOriginalFormCoefficient 𝔛 η j z := by
  classical
  let g := complexFibreGlobalChartTestSection 𝔛 j u
  let δ := complexFibreOpenLineDbar 𝔛 ⊤ g
  let ρ : 𝔛.ι → ℂ → ℂ := fun i z => (H.weight i z : ℂ) *
    conj (complexFibreOriginalFormCoefficient 𝔛 δ i z) *
    complexFibreOriginalFormCoefficient 𝔛 η i z
  have hzero : ∀ i z, z ∉ (complexFibreLineFrameChart 𝔛 i).target → ρ i z = 0 := by
    intro i z hz
    simp only [ρ, complexFibreOriginalFormCoefficient, dif_neg hz, mul_zero]
  have hrecv : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      (complexFibreLineFrameChart 𝔛 i).symm z ∉
        (complexFibreLineFrameChart 𝔛 j).source → ρ i z = 0 := by
    intro i z hi hj
    have h0 : complexFibreOriginalFormCoefficient 𝔛 δ i z = 0 :=
      complexFibreOriginalLineDbarCoefficient_globalChartTest_zero_off 𝔛 j i u hi hj
    simp only [ρ, h0, map_zero, mul_zero, zero_mul]
  have htransport : ∀ i z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source →
      ρ i z = (Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) : ℂ) *
        ρ j (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) := by
    intro i z hz
    let T := (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)
    have hp := complexFibreLineMetricPairing_transition 𝔛 H i j z hz
      (complexFibreOriginalFormCoefficient 𝔛 δ j (T z) * star (deriv T z))
      (complexFibreOriginalFormCoefficient 𝔛 η j (T z) * star (deriv T z))
    change complexFibreLineMetricPairing 𝔛 H i z (complexFibreOriginalFormCoefficient 𝔛 δ i z)
      (complexFibreOriginalFormCoefficient 𝔛 η i z) = _
    rw [formCoeff_transition δ i j hz, formCoeff_transition η i j hz]
    rw [hp]
    simp only [ρ, complexFibreLineMetricPairing, Complex.star_def, map_mul, Complex.conj_conj]
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [T]
    ring
  have hint : ∀ i : P.frames, Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * ρ i.val z) :=
    fun i => complexFibreSupportedFormPairingDensity_integrable 𝔛 P H δ η i
  have h := complexFibreSupportedDensity_partition_integral 𝔛 P j ρ hzero hrecv htransport hint
  calc
    _ = ∫ z : ℂ, ρ j z := h
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simp only [ρ, Complex.star_def]
        rw [show complexFibreOriginalFormCoefficient 𝔛 δ j z =
          complexFibreOriginalLineDbarCoefficient 𝔛 g j z from rfl,
          complexFibreOriginalLineDbarCoefficient_globalChartTest_self]

/-- The line pairing with a chart test on the left. -/
theorem linePairing_globalChartTestSection_left (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedLinePairing 𝔛 P A H (complexFibreGlobalChartTestSection 𝔛 j u) f =
      ∫ z : ℂ, ((A.weight j z * H.weight j z : ℝ) : ℂ) * star (u z) *
        complexFibreOriginalLineCoefficient 𝔛 f j z := by
  rw [← complexFibreIntegratedLinePairing_conj_symm,
    complexFibreIntegratedLinePairing_supportedChartTest]
  rw [show star (∫ z : ℂ, ((A.weight j z * H.weight j z : ℝ) : ℂ) *
      star (complexFibreOriginalLineCoefficient 𝔛 f j z) * u z) =
      ∫ z : ℂ, star (((A.weight j z * H.weight j z : ℝ) : ℂ) *
        star (complexFibreOriginalLineCoefficient 𝔛 f j z) * u z) by
    simpa only [Complex.star_def] using (integral_conj (f := fun z : ℂ =>
      ((A.weight j z * H.weight j z : ℝ) : ℂ) *
        star (complexFibreOriginalLineCoefficient 𝔛 f j z) * u z)).symm]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring

section Dual

variable (hdual : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
  H₂.weight i z * (A.weight i z * H₁.weight i z) = 1)
include hdual

theorem dual_mul_eq_one {i : 𝔛.ι} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    (H₁.weight i z : ℂ) * ((A.weight i z * H₂.weight i z : ℝ) : ℂ) = 1 := by
  have h := hdual i z hz
  rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  linarith [h]

/-- The chart integration by parts against a single chart test. -/
theorem chart_ibp (hS : IsSpinLine 𝔛) (j : 𝔛.ι) (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ))
    (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    (∫ z : ℂ, (H₁.weight j z : ℂ) * star (chartDbar (complexFibreLineFrameTarget 𝔛 j) u z) *
        complexFibreOriginalFormCoefficient 𝔛 (hodgeForm A H₂ hS s) j z) =
      -∫ z : ℂ, ((A.weight j z * H₁.weight j z : ℝ) : ℂ) * star (u z) *
        complexFibreOriginalLineCoefficient 𝔛
          (hodgeSection H₂ hS (complexFibreOpenLineDbar 𝔛 ⊤ s)) j z := by
  classical
  let Ω := complexFibreLineFrameTarget 𝔛 j
  let R := complexFibreOpenLineZeroRepresentative 𝔛 ⊤ s j
  have hR : ContDiffOn ℝ ∞ R Ω :=
    ((complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ s j).1.mono
      (fun _ hz => ⟨hz, mem_univ _⟩))
  let C : ℂ → ℂ := fun z => star (R z)
  have hC : ContDiffOn ℝ ∞ C Ω :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hR
  have hibp := chartSmoothCoefficient_dbar_formalAdjoint u hC
  have hut : ∀ z, z ∉ (complexFibreLineFrameChart 𝔛 j).target → u z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun ht => hz (u.tsupport_subset ht))
  have hdt : ∀ z, z ∉ (complexFibreLineFrameChart 𝔛 j).target → localDbar u z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun ht => hz ((chartDbar_support Ω u).trans
      u.tsupport_subset ht))
  calc
    _ = ∫ z, star (localDbar u z) * C z := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target
        · rw [hodgeForm_coeff, complexFibreOriginalLineCoefficient_eq_representative 𝔛 s j hz,
            chartDbar_apply]
          have h1 := dual_mul_eq_one A H₁ H₂ hdual hz
          change _ = star (localDbar u z) * star (R z)
          linear_combination (star (localDbar u z) * star (R z)) * h1
        · simp only [chartDbar_apply, hdt z hz, star_zero, mul_zero, zero_mul]
    _ = ∫ z, star (u z) * (-localDpartial C z) := hibp
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target
        · have hdiff : DifferentiableAt ℝ C z :=
            (hC.contDiffAt (Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)
          rw [localDpartial_eq_star_localDbar_star hdiff, hodgeSection_coeff]
          simp only [C, star_star]
          rw [show (fun w => R w) = R from rfl]
          rw [show complexFibreOriginalFormCoefficient 𝔛 (complexFibreOpenLineDbar 𝔛 ⊤ s) j z =
              complexFibreOriginalLineDbarCoefficient 𝔛 s j z from rfl,
            complexFibreOriginalLineDbarCoefficient_eq_representative 𝔛 s j hz]
          have h1 := dual_mul_eq_one A H₂ H₁ (fun i z hz => by
            have := hdual i z hz; linarith [this]) hz
          change star (u z) * -star (localDbar R z) = -(_ * star (u z) * (_ * star (localDbar R z)))
          linear_combination (star (u z) * star (localDbar R z)) * h1
        · simp only [hut z hz, star_zero, zero_mul, mul_zero, neg_zero]

end Dual

end ArithCoh.Archimedean.AtlasPort.HodgeStar
