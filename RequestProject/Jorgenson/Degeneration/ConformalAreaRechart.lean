module
public import RequestProject.Jorgenson.Degeneration.ConformalMetricEnlargement
public import RequestProject.Jorgenson.Degeneration.ConformalGlobalArea

/-! Reading the same metric on a different compatible covering atlas gives
EXACTLY the same native surface measure, proved through the combined atlas
and original local measure uniqueness. No area comparison is an input. -/
@[expose] public noncomputable section
open Set Topology MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Conformal
open Plumbing
variable {M ι κ : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
variable {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
variable (d : κ → OpenPartialHomeomorph M ℂ)
variable (hhol : ∀ i j, transition (Sum.elim c d) i j ∈ complexGroupoid)

theorem AtlasMetric.enlarged_chartArea_old (i : ι) :
    (A.enlarged d hhol).chartArea (Sum.inl i) = A.chartArea i := by
  change ((volume.restrict (c i).target).withDensity
    (fun z => ENNReal.ofReal ((A.enlarged d hhol).weight (Sum.inl i) z))).map (c i).symm =
      ((volume.restrict (c i).target).withDensity
        (fun z => ENNReal.ofReal (A.weight i z))).map (c i).symm
  apply congrArg (fun μ : Measure ℂ => μ.map (c i).symm)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (c i).open_target.measurableSet] with z hz
  rw [A.enlarged_weight_old d hhol i hz]

theorem AtlasMetric.enlarged_chartArea_new
    (hcover : ∀ p : M, ∃ i, p ∈ (d i).source) (i : κ) :
    (A.enlarged d hhol).chartArea (Sum.inr i) =
      (A.rechart d hhol hcover).chartArea i := rfl

variable [SecondCountableTopology M] [Nonempty M]

theorem AtlasMetric.enlarged_area : (A.enlarged d hhol).area = A.area := by
  apply A.area_unique
  intro i s hs hsub
  rw [(A.enlarged d hhol).area_apply (Sum.inl i) s hs hsub,
    A.enlarged_chartArea_old d hhol i]

theorem AtlasMetric.rechart_area
    (hcover : ∀ p : M, ∃ i, p ∈ (d i).source) :
    (A.rechart d hhol hcover).area = A.area := by
  have hh : (A.enlarged d hhol).area = (A.rechart d hhol hcover).area := by
    apply (A.rechart d hhol hcover).area_unique
    intro i s hs hsub
    rw [(A.enlarged d hhol).area_apply (Sum.inr i) s hs hsub,
      A.enlarged_chartArea_new d hhol hcover i]
  exact hh.symm.trans (A.enlarged_area d hhol)

end ArithCoh.Jorgenson.Degeneration.Conformal
