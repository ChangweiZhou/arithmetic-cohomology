module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Genuine radial L² measurability from a literal jointly measurable representative -/
@[expose] public noncomputable section
open MeasureTheory Set Topology
open scoped ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- This uses actual L² distances, computed by their squared-error integrals.
Point evaluation of an L² class is never treated as a bounded functional. -/
theorem radialL2_stronglyMeasurable_of_joint {A : Type*} [MeasurableSpace A]
    (f : A → RadialL2) (g : A → ℝ → ℂ)
    (hg : Measurable (Function.uncurry g))
    (he : ∀ a, (f a : ℝ → ℂ) =ᵐ[volume] g a) :
    StronglyMeasurable f := by
  classical
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  borelize ↥RadialL2
  have hn (v : RadialL2) : Measurable (fun a => ‖f a - v‖) := by
    have hm : Measurable (fun p : A × ℝ => ‖g p.1 p.2 - v p.2‖ ^ 2) :=
      (hg.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).norm.pow_const 2
    have hI := hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    have hs (a : A) : ‖f a - v‖ ^ 2 = ∫ r : ℝ, ‖g a r - v r‖ ^ 2 := by
      have hh : ‖f a - v‖ ^ 2 = ∫ r : ℝ, ‖(f a - v) r‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
      rw [hh]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (f a) v, he a] with r h1 h2
      rw [h1, Pi.sub_apply, h2]
    have heq : (fun a => ‖f a - v‖) = fun a => Real.sqrt (∫ r : ℝ, ‖g a r - v r‖ ^ 2) := by
      funext a
      rw [← hs a, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact Real.continuous_sqrt.measurable.comp hI.measurable
  let B : Set (Set RadialL2) := Set.range (fun p : RadialL2 × ℝ => Metric.ball p.1 p.2)
  have hB : TopologicalSpace.IsTopologicalBasis B := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨⟨v, r⟩, rfl⟩
      exact Metric.isOpen_ball
    · intro v U hv hU
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU v hv
      exact ⟨Metric.ball v r, ⟨(v, r), rfl⟩, Metric.mem_ball_self hr, hsub⟩
  have hf : Measurable f := by
    rw [BorelSpace.measurable_eq (α := ↥RadialL2), hB.borel_eq_generateFrom]
    apply measurable_generateFrom
    rintro _ ⟨⟨v, r⟩, rfl⟩
    change MeasurableSet {a | dist (f a) v < r}
    simpa only [dist_eq_norm] using measurableSet_lt (hn v) measurable_const
  exact hf.stronglyMeasurable

end ArithCoh.Jorgenson.Degeneration.Spin
