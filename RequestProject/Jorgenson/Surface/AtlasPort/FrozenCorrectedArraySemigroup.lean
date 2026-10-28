module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedArraySpectralIdentification

/-! The literal corrected array has the semigroup law inside its genuine
positive-time construction window. The proof uses the identified action
C Heat(t) R M, the proved multiplier relation M C = C and R C = id. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "Q" => complexFibreFrozenChartKernelOperator 𝔛 P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H

theorem complexFibreFrozenCorrectedArray_semigroup_apply
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hstτ : s + t ≤ τ) (u : P.frames → ChartL2) :
    Q (s + t) u - Correction (s + t) u =
      Q s (Q t u - Correction t u) - Correction s (Q t u - Correction t u) := by
  have hsτ : s ≤ τ := (le_add_of_nonneg_right ht.le).trans hstτ
  have htτ : t ≤ τ := (le_add_of_nonneg_left hs.le).trans hstτ
  rw [complexFibreFrozenCorrectedArray_eq_integratedHeat 𝔛 P A H (add_pos hs ht) hstτ u,
    complexFibreFrozenCorrectedArray_eq_integratedHeat 𝔛 P A H hs hsτ,
    complexFibreFrozenCorrectedArray_eq_integratedHeat 𝔛 P A H ht htτ u,
    complexFibreFrozenChartMultiplier_coordinates, complexFibreFiniteChartSynthesis_coordinates,
    complexFibreIntegratedHeatReal_add 𝔛 P A H hs.le ht.le]
  rfl

theorem complexFibreFrozenCorrectedArray_semigroup
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hstτ : s + t ≤ τ) :
    Q (s + t) - Correction (s + t) = (Q s - Correction s).comp (Q t - Correction t) := by
  apply ContinuousLinearMap.ext
  intro u
  exact complexFibreFrozenCorrectedArray_semigroup_apply 𝔛 P A H hs ht hstτ u

theorem complexFibreFrozenCorrectedArray_half_time
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    Q t - Correction t =
      (Q (t / 2) - Correction (t / 2)).comp (Q (t / 2) - Correction (t / 2)) := by
  have h := complexFibreFrozenCorrectedArray_semigroup 𝔛 P A H
    (half_pos ht) (half_pos ht) (show t / 2 + t / 2 ≤ τ by simpa only [add_halves] using htτ)
  simpa only [add_halves] using h

end ArithCoh.Archimedean.AtlasPort