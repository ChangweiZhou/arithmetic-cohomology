module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferEnergy
public import RequestProject.Jorgenson.Gluing.ExteriorTransferGamma

/-!
# The exterior transfer, part 12: `q_eq` and `m_eq` (T5/T6)

`transfer_q_eq`, `transfer_m_eq`: the outside ∂̄-energy and the outside mass of the transferred
section `E f` on the matched capped base (cut radii `ρ₂`, `|τ|/ρ₁`) are those of `f` on the
flat-neck fibre (cut annulus `ρ₁ < |z| ≤ ρ₂`) — `outside_identity` with the pointwise density
agreements of `ExteriorTransferDensity`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

section QM

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4) (L : ℝ)
  (k₁ : Real.sqrt 2 * capRadius L < ρ₂) (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁)

include k₁ k₂ in
set_option maxHeartbeats 1000000 in
/-- **`q_eq`**: equal outside ∂̄-energies. -/
theorem transfer_q_eq (f : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) :
    complexFibreIntegratedDbarEnergy _ Pc
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (complexFibreLineEnergySectionEquiv _ _ _ _
          (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f)) -
      ((∫ z, (ball (0 : ℂ) ρ₂).indicator (complexFibreLineDbarEnergyDensity _
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _
            (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f)) e₁) z) +
        ∫ z, (ball (0 : ℂ) (‖τ.value‖ / ρ₁)).indicator (complexFibreLineDbarEnergyDensity _
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _
            (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f)) e₂) z) =
    complexFibreIntegratedDbarEnergy _ Pt (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) -
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z := by
  rw [equiv_transferLin]
  set g := transferSec B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) (secondCut τ h₁ h₁₂ h₂)
    (complexFibreLineEnergySectionEquiv _ _ _ _ f)
  set f' := complexFibreLineEnergySectionEquiv _ _ _ _ f
  exact outside_identity B τ S P e₁ e₂ he₁ he₂ hcharts Pc Pt h₁ h₁₂ h₂
    (complexFibreLineDbarEnergyDensity _ (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) g)
    (complexFibreLineDbarEnergyDensity _ (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f')
    (dbarDensityLaw _ _ g) (dbarDensityLaw _ _ f')
    (fun c z hz => region_dbarDensity_zero_off _ g c z hz)
    (fun i z hz => region_dbarDensity_zero_off _ f' i z hz)
    (fun c z hz => dbarDensity_ext B S P e₁ e₂ he₁ he₂ hcharts A L f' _ _ c hz)
    (fun u hu hu1 => dbarDensity_first B S P e₁ e₂ he₁ he₂ hcharts A L h₁ h₁₂ h₂ f' _ k₁ hu hu1)
    (fun w hw hw1 => dbarDensity_second B S P e₁ e₂ he₁ he₂ hcharts A L h₁ h₁₂ h₂ f' _ k₂ hw hw1)

include k₁ k₂ in
set_option maxHeartbeats 1000000 in
/-- **`m_eq`**: equal outside masses. -/
theorem transfer_m_eq (f : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) :
    complexFibreIntegratedScalarEnergy _ Pc
        (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (complexFibreLineEnergySectionEquiv _ _ _ _
          (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f)) -
      ((∫ z, (ball (0 : ℂ) ρ₂).indicator (complexFibreLineScalarEnergyDensity _
          (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _
            (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f)) e₁) z) +
        ∫ z, (ball (0 : ℂ) (‖τ.value‖ / ρ₁)).indicator (complexFibreLineScalarEnergyDensity _
          (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
          (complexFibreLineEnergySectionEquiv _ _ _ _
            (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f)) e₂) z) =
    complexFibreIntegratedScalarEnergy _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) -
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z := by
  rw [equiv_transferLin]
  set g := transferSec B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) (secondCut τ h₁ h₁₂ h₂)
    (complexFibreLineEnergySectionEquiv _ _ _ _ f)
  set f' := complexFibreLineEnergySectionEquiv _ _ _ _ f
  exact outside_identity B τ S P e₁ e₂ he₁ he₂ hcharts Pc Pt h₁ h₁₂ h₂
    (complexFibreLineScalarEnergyDensity _ (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L) g)
    (complexFibreLineScalarEnergyDensity _ (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f')
    (scalarDensityLaw _ _ _ g) (scalarDensityLaw _ _ _ f')
    (fun c z hz => region_scalarDensity_zero_off _ _ g c z hz)
    (fun i z hz => region_scalarDensity_zero_off _ _ f' i z hz)
    (fun c z hz => scalarDensity_ext B S P e₁ e₂ he₁ he₂ hcharts A L f' _ _ c hz)
    (fun u hu hu1 => scalarDensity_first B S P e₁ e₂ he₁ he₂ hcharts A L h₁ h₁₂ h₂ f' _ k₁ hu hu1)
    (fun w hw hw1 => scalarDensity_second B S P e₁ e₂ he₁ he₂ hcharts A L h₁ h₁₂ h₂ f' _ k₂ hw hw1)

end QM

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
