module

public import RequestProject.Archimedean.ChartWeakDbarSmoothRegularity
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Gluing local smooth representatives of one measurable class

Smooth local representatives of the same function agree pointwise on open
intersections, because complex Lebesgue measure is positive on nonempty opens.
The resulting smooth function represents the original class on the whole
open set. Local nullity implies global nullity in the second-countable plane.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

/-- Smooth representatives of a fixed scalar function glue on any complex
open. The local representatives carry no compatibility assumptions. -/
theorem exists_contDiffOn_ae_eq_of_local
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hloc : ∀ a ∈ U, ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g V ∧ g =ᵐ[volume.restrict V] f) :
    ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g U ∧ g =ᵐ[volume.restrict U] f := by
  classical
  choose V hVo hmem hsub g hg heq using (fun a : U => hloc a.val a.property)
  have hcompat (a b : U) : EqOn (g a) (g b) (V a ∩ V b) := by
    have ha : g a =ᵐ[volume.restrict (V a ∩ V b)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (heq a)
    have hb : g b =ᵐ[volume.restrict (V a ∩ V b)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (heq b)
    have hae : g a =ᵐ[volume.restrict (V a ∩ V b)] g b :=
      ha.trans hb.symm
    exact Measure.eqOn_open_of_ae_eq hae ((hVo a).inter (hVo b))
      ((hg a).continuousOn.mono inter_subset_left)
      ((hg b).continuousOn.mono inter_subset_right)
  let G : ℂ → ℂ := fun z => if hz : z ∈ U then g ⟨z, hz⟩ z else 0
  have hlocal (a : U) {z : ℂ} (hz : z ∈ V a) : G z = g a z := by
    have hzU := hsub a hz
    change (if hz : z ∈ U then g ⟨z, hz⟩ z else 0) = _
    rw [dif_pos hzU]
    exact hcompat ⟨z, hzU⟩ a ⟨hmem ⟨z, hzU⟩, hz⟩
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    let a : U := ⟨z, hz⟩
    have hga : ContDiffAt ℝ ∞ (g a) z :=
      (hg a).contDiffAt ((hVo a).mem_nhds (hmem a))
    apply (hga.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(hVo a).mem_nhds (hmem a)] with y hy
    exact hlocal a hy
  · have hnull : volume {z | z ∈ U ∧ G z ≠ f z} = 0 := by
      apply measure_null_of_locally_null
      intro z hz
      let a : U := ⟨z, hz.1⟩
      refine ⟨V a ∩ {y | y ∈ U ∧ G y ≠ f y}, ?_, ?_⟩
      · exact inter_mem
          (mem_nhdsWithin_of_mem_nhds ((hVo a).mem_nhds (hmem a))) self_mem_nhdsWithin
      · apply measure_mono_null (t := {y | ¬ (y ∈ V a → g a y = f y)})
          ?_ (ae_iff.mp (ae_imp_of_ae_restrict (heq a)))
        intro y hy h
        exact hy.2.2 ((hlocal a hy.1).trans (h hy.1))
    apply (ae_restrict_iff' hU.measurableSet).mpr
    apply ae_iff.mpr
    simpa only [Classical.not_imp] using hnull

/-- The local weak dbar regularity theorem consequently yields one smooth
representative on the whole requested open. -/
theorem ChartHasWeakDbarOn.exists_contDiffOn_ae_eq
    {u : ChartL2} {v : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ChartHasWeakDbarOn u v U) (hv : ContDiffOn ℝ ∞ v U) :
    ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g U ∧ g =ᵐ[volume.restrict U] u := by
  apply exists_contDiffOn_ae_eq_of_local hU
  intro a ha
  obtain ⟨r, hr, hrU, g, hg, heq⟩ := h.exists_contDiff_ae_eq_nhds hU hv ha
  exact ⟨ball a r, isOpen_ball, mem_ball_self hr, hrU, g, hg.contDiffOn,
    (ae_restrict_iff' isOpen_ball.measurableSet).mpr heq⟩

end ArithCoh.Archimedean
