module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import RequestProject.Archimedean.ChartHeatTimeConvolution

/-! Positive-time strong continuity is sufficient for measurable acting
compositions; the half-power bounds then give the actual Beta integrability. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

local instance positiveActionRealSpace : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y
attribute [local instance 101] secondCountableTopologyEither_of_left

variable (E : ℝ → X →L[ℂ] Y)
  (hE : ∀ w : X, ∀ t : ℝ, 0 < t → ContinuousAt (fun τ => E τ w) t)

include hE in
theorem positiveStrongAction_uncurry (v : ℝ → X) (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun p : {r : ℝ // 0 < r} × ℝ => E p.1.val (v p.2)) := by
  have hc (w : X) : Continuous (fun r : {r : ℝ // 0 < r} => E r.val w) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (hE w r r.property).comp
      (f := fun r : {r : ℝ // 0 < r} => r.val) (x := r) continuous_subtype_val.continuousAt
  exact stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun s => hc (v s)) (fun r => (E r.val).continuous.comp_stronglyMeasurable hv)

include hE in
theorem positiveStrongAction_shift_aestronglyMeasurable
    (u : ℝ → X) (t : ℝ) (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 t))) :
    AEStronglyMeasurable (fun s => E (t - s) (u s)) (volume.restrict (Ioo 0 t)) := by
  classical
  let v := hu.mk u
  have hv : StronglyMeasurable v := hu.stronglyMeasurable_mk
  let d := fun s : ℝ => if s < t then t - s else 1
  have hd (s : ℝ) : 0 < d s := by
    dsimp [d]
    split_ifs with hs
    · exact sub_pos.mpr hs
    · exact zero_lt_one
  let ρ := fun s : ℝ => (⟨d s, hd s⟩ : {r : ℝ // 0 < r})
  have hdm : Measurable d :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.sub measurable_id) measurable_const
  have hρ : Measurable ρ := hdm.subtype_mk
  have hm : StronglyMeasurable (fun s : ℝ => E (ρ s).val (v s)) :=
    (positiveStrongAction_uncurry E hE v hv).comp_measurable (hρ.prodMk measurable_id)
  apply hm.aestronglyMeasurable.congr
  filter_upwards [hu.ae_eq_mk, ae_restrict_mem measurableSet_Ioo] with s he hs
  have hst : s < t := hs.2
  simp only [ρ, d, if_pos hst, he, v]

include hE in
theorem positiveStrongAction_shift_integrable
    (u : ℝ → X) {t B M : ℝ} (ht : 0 < t)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 t)))
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hEnorm : ∀ τ ∈ Ioo 0 t, ‖E τ‖ ≤ B * (Real.sqrt τ)⁻¹)
    (hunorm : ∀ s ∈ Ioo 0 t, ‖u s‖ ≤ M * (Real.sqrt s)⁻¹) :
    IntegrableOn (fun s => E (t - s) (u s)) (Ioo 0 t) := by
  apply ((integrableOn_chartHeatTime_inv_sqrt_pair ht).const_mul (B * M)).mono'
    (positiveStrongAction_shift_aestronglyMeasurable E hE u t hu)
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  have hτ : t - s ∈ Ioo 0 t := ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩
  calc
    _ ≤ ‖E (t - s)‖ * ‖u s‖ := (E (t - s)).le_opNorm _
    _ ≤ (B * (Real.sqrt (t - s))⁻¹) * (M * (Real.sqrt s)⁻¹) :=
      mul_le_mul (hEnorm (t - s) hτ) (hunorm s hs) (norm_nonneg _) (by positivity)
    _ = (B * M) * ((Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹) := by ring

end ArithCoh.Archimedean
