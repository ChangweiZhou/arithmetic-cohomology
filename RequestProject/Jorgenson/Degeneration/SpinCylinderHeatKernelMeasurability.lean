module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelSeries
public import Mathlib.Logic.Equiv.Nat

/-! # Joint measurability of the actual all-mode cylinder kernel series -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeatKernelSeries_measurable (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry (cylinderHeatKernelSeries ℓ hℓ ht)) := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  apply measurable_of_tendsto_metrizable
    (fun k => Finset.measurable_sum (Finset.range k)
      (fun j _ => cylinderHeatKernelMode_measurable ℓ hℓ (e j) ht))
  apply tendsto_pi_nhds.mpr
  intro z
  have hs : HasSum (fun j : ℕ => cylinderHeatKernelMode ℓ hℓ (e j) ht z.1 z.2)
      (cylinderHeatKernelSeries ℓ hℓ ht z.1 z.2) :=
    (e.hasSum_iff (f := fun n : ℤ => cylinderHeatKernelMode ℓ hℓ n ht z.1 z.2)
      (a := cylinderHeatKernelSeries ℓ hℓ ht z.1 z.2)).mpr
        (cylinderHeatKernelSeries_hasSum ℓ hℓ ht z.1 z.2)
  exact hs.tendsto_sum_nat

end ArithCoh.Jorgenson.Degeneration.Spin
