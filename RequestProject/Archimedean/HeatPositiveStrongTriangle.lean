module

public import RequestProject.Archimedean.HeatPositiveStrongAction
public import Mathlib.MeasureTheory.Measure.Prod

/-! Joint measurability of a Volterra triangle from positive-time strong
continuity. The family need not be continuous or bounded at time zero. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

variable (E : ℝ → X →L[ℂ] Y)
  (hE : ∀ w : X, ∀ t : ℝ, 0 < t → ContinuousAt (fun τ => E τ w) t)

include hE in
theorem positiveStrongAction_triangle_stronglyMeasurable
    (u : ℝ → X) (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then E (p.1 - p.2) (u p.2) else 0) := by
  classical
  let d : ℝ × ℝ → ℝ := fun p => if p.2 < p.1 then p.1 - p.2 else 1
  have hd (p : ℝ × ℝ) : 0 < d p := by
    dsimp only [d]
    split_ifs with hp
    · exact sub_pos.mpr hp
    · exact zero_lt_one
  let ρ : ℝ × ℝ → {r : ℝ // 0 < r} := fun p => ⟨d p, hd p⟩
  have hdm : Measurable d :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (measurable_fst.sub measurable_snd) measurable_const
  have hρ : Measurable ρ := hdm.subtype_mk
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => E (ρ p).val (u p.2)) :=
    (positiveStrongAction_uncurry E hE u hu).comp_measurable (hρ.prodMk measurable_snd)
  have hmasked : StronglyMeasurable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then E (ρ p).val (u p.2) else 0) := StronglyMeasurable.ite
    (measurableSet_lt measurable_snd measurable_fst) hm
    (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ × ℝ => (0 : Y)))
  convert hmasked using 1
  funext p
  by_cases hp : p.2 < p.1
  · simp only [ρ, d, if_pos hp]
  · simp only [if_neg hp]

include hE in
theorem positiveStrongAction_triangle_aestronglyMeasurable
    (u : ℝ → X) (μ ν : Measure ℝ) (hu : AEStronglyMeasurable u ν) :
    AEStronglyMeasurable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then E (p.1 - p.2) (u p.2) else 0) (μ.prod ν) := by
  classical
  have hm := positiveStrongAction_triangle_stronglyMeasurable E hE
    (hu.mk u) hu.stronglyMeasurable_mk
  apply hm.aestronglyMeasurable.congr
  have he : (fun p : ℝ × ℝ => u p.2) =ᵐ[μ.prod ν] fun p => hu.mk u p.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hu.ae_eq_mk
  filter_upwards [he] with p hp
  simp only [hp]

end ArithCoh.Archimedean
