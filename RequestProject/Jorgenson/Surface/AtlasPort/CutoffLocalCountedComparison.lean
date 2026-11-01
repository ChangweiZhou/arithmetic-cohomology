module

public import RequestProject.Jorgenson.Surface.AtlasPort.CutoffLocalGlobalComparison
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedCountedSemigroup

/-! Local source inputs are inserted into one genuine chart component.
Flatness of the local and global cutoffs cancels their two actual initial
multipliers. The received local/global comparison consequently has one
receiving partition weight, with no extra source partition weight. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance cutoffLocalCountedComparisonIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance cutoffLocalCountedComparisonIndexDecidable : DecidableEq P.frames := Classical.decEq _
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "Co" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "R₀" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "M₀" => complexFibreFrozenChartMultiplier 𝔛 P
local notation "Heat" => complexFibreIntegratedHeatReal 𝔛 P A H
local notation "Schur" => complexFibreFrozenCorrectedCountedSchur 𝔛 P A H
local notation "τg" => complexFibreFrozenResidualResolventTime 𝔛 P A H

variable (j : P.frames)
local notation "R" => complexFibreFrozenResidualReceivingMap 𝔛 P A H j
local notation "ψg" => complexFibrePartitionTargetCutoff 𝔛 P j

theorem complexFibreFrozenCorrectedCountedSchur_single_flat
    (S : Set ℂ) (u : ChartL2) (hu : ∀ᵐ y ∂volume, y ∉ S → u y = 0)
    (hglobal : ∀ y ∈ S, ψg y = 1)
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τg) :
    (Schur t ht htτ).operator (U (Pi.single j u)) = U (Co (Heat t (R u))) := by
  classical
  have hM : complexFibreFrozenLocalMultiplier 𝔛 P j u = u := by
    apply Lp.ext
    filter_upwards [complexFibreFrozenLocalMultiplier_ae 𝔛 P j u,hu] with y hy hu0
    rw [hy]
    by_cases hyS : y ∈ S
    · simp only [hglobal y hyS,Complex.ofReal_one,one_pow,one_mul]
    · simp only [hu0 hyS,mul_zero]
  have hMsingle : M₀ (Pi.single j u) = Pi.single j u := by
    funext i
    rw [complexFibreFrozenChartMultiplier_apply]
    by_cases hij : i = j
    · subst i
      simpa using hM
    · simp [Pi.single,hij]
  have hRsingle : R₀ (Pi.single j u) = R u := by
    rw [complexFibreFiniteChartSynthesis_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
      rfl
    · intro i hi hij
      simp [Pi.single,hij]
    · simp
  have hVU : V (U (Pi.single j u)) = Pi.single j u := by
    funext i
    exact finiteChartPlaneL2Slice_assemble P.frames (Pi.single j u) i
  rw [complexFibreFrozenCorrectedCountedSchur_eq_integratedHeat_comp 𝔛 P A H ht htτ]
  change U (Co (Heat t (R₀ (M₀ (V (U (Pi.single j u))))))) = _
  rw [hVU,hMsingle,hRsingle]

variable (ψ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Kl" => chartHeatLocalCorrectedOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Fop" => chartHeatLocalVolterraDefectOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ

theorem complexFibreCutoffCorrectedOperator_eq_counted_add_defect
    (hψsupport : tsupport ψ ⊆ tsupport ψg)
    (S : Set ℂ) (u : ChartL2) (hu : ∀ᵐ y ∂volume, y ∉ S → u y = 0)
    (hlocal : ∀ y ∈ S, ψ y = 1) (hglobal : ∀ y ∈ S, ψg y = 1)
    {t : ℝ} (ht : 0 < t) (htlocal : t ≤ τl) (htglobal : t ≤ τg) :
    U (Co (R (Kl t u))) = (Schur t ht htglobal).operator (U (Pi.single j u)) +
      U (Co (∫ s in Ioo 0 t, Heat (t-s) (R (Fop s u)))) := by
  have hM : chartCutoffL2Multiplier ψ ψ hψ hψ u = u :=
    chartCutoffL2Multiplier_eq_self_of_support ψ ψ hψ hψ u S hu hlocal hlocal
  have heq := congrArg (fun v : ComplexFibreLineL2 𝔛 P A H => U (Co v))
    (complexFibreCutoffCorrectedOperator_eq_heat_add_defect 𝔛 P A H j ψ hψ
      hψsupport ht htlocal htglobal u)
  rw [hM] at heq
  simp only [map_add] at heq
  rw [← complexFibreFrozenCorrectedCountedSchur_single_flat 𝔛 P A H j
    S u hu hglobal ht htglobal] at heq
  exact heq

end ArithCoh.Archimedean.AtlasPort