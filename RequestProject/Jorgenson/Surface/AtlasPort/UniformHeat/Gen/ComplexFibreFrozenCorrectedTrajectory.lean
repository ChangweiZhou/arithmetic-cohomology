module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedTrajectory
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial

/-! The literal positive-time corrected family, with its proved initial
value prescribed at zero, is a continuous original-carrier trajectory.
No identity action of the raw zero-time kernel is asserted.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

theorem complexFibreFrozenCorrectedTrajectory_continuousOn
    (f : ComplexFibreLineL2 𝔛 P A H) :
    ContinuousOn
      (fun t : ℝ => if t = 0 then f else complexFibreFrozenCorrectedOperator 𝔛 P A H ED t f)
      (Icc 0 τ) := by
  let u : ℝ → ComplexFibreLineL2 𝔛 P A H :=
    fun t => if t = 0 then f else complexFibreFrozenCorrectedOperator 𝔛 P A H ED t f
  have hp : ContinuousOn u (Ioc 0 τ) := by
    apply (complexFibreFrozenCorrectedOperator_continuousOn 𝔛 P A H ED f).congr
    intro t ht
    simp only [u, if_neg (ne_of_gt ht.1)]
  have hz : ContinuousWithinAt u (Ioi 0) 0 := by
    have he : u =ᶠ[𝓝[>] (0 : ℝ)]
        fun t => complexFibreFrozenCorrectedOperator 𝔛 P A H ED t f := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : (0 : ℝ) < t := ht
      simp only [u, if_neg (ne_of_gt htpos)]
    have h := (tendsto_complexFibreFrozenCorrectedOperator 𝔛 P A H ED f).congr' he.symm
    simpa only [ContinuousWithinAt, u, if_pos rfl] using h
  intro t ht
  change ContinuousWithinAt u (Icc 0 τ) t
  by_cases hzero : t = 0
  · subst t
    apply hz.insert.mono
    intro s hs
    by_cases hs0 : s = 0
    · exact Or.inl hs0
    · exact Or.inr (lt_of_le_of_ne hs.1 (Ne.symm hs0))
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
    apply (hp t ⟨htpos, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htpos), self_mem_nhdsWithin] with s hs hsτ
    exact ⟨hs, hsτ.2⟩

end ArithCoh.Archimedean.AtlasPort.UHG