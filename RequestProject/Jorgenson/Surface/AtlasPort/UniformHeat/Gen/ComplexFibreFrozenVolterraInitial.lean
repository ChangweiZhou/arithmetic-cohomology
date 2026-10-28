module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenVolterraInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent

/-! The literal counted Volterra correction vanishes in operator norm at
time zero on the actual finite chart product. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "B" => ED.B
local notation "b" => ED.b
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

theorem complexFibreFrozenVolterraCorrectionArray_norm_le_all (t : ℝ) :
    ‖complexFibreFrozenVolterraCorrectionArray 𝔛 P A H ED t‖ ≤
      ((Fintype.card P.frames : ℝ) * (4 * B * b)) * Real.sqrt t := by
  classical
  by_cases ht : 0 < t ∧ t ≤ τ
  · exact complexFibreFrozenVolterraCorrectionArray_norm_le 𝔛 P A H ED t ht.1 ht.2
  · rw [complexFibreFrozenVolterraCorrectionArray, dif_neg ht, norm_zero]
    have hB := ED.B_pos
    have hb := ED.b_pos
    positivity

theorem tendsto_complexFibreFrozenVolterraCorrectionArray_zero :
    Tendsto (complexFibreFrozenVolterraCorrectionArray 𝔛 P A H ED)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ =>
      ((Fintype.card P.frames : ℝ) * (4 * B * b)) * Real.sqrt t) :=
    continuous_const.mul Real.continuous_sqrt
  apply squeeze_zero_norm' (Eventually.of_forall
    (complexFibreFrozenVolterraCorrectionArray_norm_le_all 𝔛 P A H ED))
  simpa only [Real.sqrt_zero, mul_zero] using hc.tendsto 0

end ArithCoh.Archimedean.AtlasPort.UHG