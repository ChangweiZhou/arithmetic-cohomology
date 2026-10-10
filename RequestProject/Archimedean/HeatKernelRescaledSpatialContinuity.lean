module

public import RequestProject.Archimedean.HeatKernelResidualProfile
public import RequestProject.Archimedean.HeatKernelMassSupProfile
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Fresh reconstruction of the spatial continuity step for a rescaled
time convolution. A finite-measure common source support and the actual
half-power kernel envelopes supply the dominated-convergence bound.
No continuity of a convolution is assumed. Fresh Lean check required. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace ArithCoh.Archimedean

def heatPositiveTimeStrip {X : Type*} (δ T : ℝ) : Set (ℝ × X × X) :=
  {p | δ ≤ p.1 ∧ p.1 ≤ T}

def HeatKernelStripContinuous {X : Type*} [TopologicalSpace X]
    (K : ℝ → X → X → ℂ) (T : ℝ) : Prop :=
  ∀ δ, 0 < δ → ContinuousOn (fun p : ℝ × X × X => K p.1 p.2.1 p.2.2)
    (heatPositiveTimeStrip δ T)

def HeatKernelSourceSupport {X : Type*} (K : ℝ → X → X → ℂ) (T : ℝ) (S : Set X) : Prop :=
  ∀ t, 0 < t → t ≤ T → ∀ x y, y ∉ S → K t x y = 0

theorem heatResidualProfile_div_le {C a u : ℝ} (hC : 0 ≤ C)
    (ha : 0 < a) (hau : a ≤ u) :
    heatResidualProfile C 0 u / u ≤ (C / Real.sqrt a) / a := by
  simp only [heatResidualProfile, pow_zero, mul_one]
  have hu : 0 < u := ha.trans_le hau
  calc
    (C / Real.sqrt u) / u ≤ (C / Real.sqrt a) / u :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hau)) hu.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) ha hau

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [FirstCountableTopology X]
  (μ : Measure X) [SFinite μ]

/-- For a fixed interior rescaled time, the actual spatial integral is
jointly continuous on each closed positive-time strip. -/
theorem continuousOn_heatRescaledSpatialCompose
    {K L : ℝ → X → X → ℂ} {C D T δ r : ℝ} {S : Set X}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : MeasureHeatKernelEnvelope μ K (heatResidualProfile C 0) T)
    (hL : MeasureHeatKernelEnvelope μ L (heatResidualProfile D 0) T)
    (hKc : HeatKernelStripContinuous K T) (hLc : HeatKernelStripContinuous L T)
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤)
    (hsource : HeatKernelSourceSupport K T S) (hδ : 0 < δ) (hr : r ∈ Ioo 0 1) :
    ContinuousOn (fun p : ℝ × X × X =>
      spatialKernelCompose μ (K (p.1 * (1 - r))) (L (p.1 * r)) p.2.1 p.2.2)
      (heatPositiveTimeStrip δ T) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  let a := δ * (1 - r)
  let b := δ * r
  have ha : 0 < a := mul_pos hδ h1r
  have hb : 0 < b := mul_pos hδ hr.1
  let F : (ℝ × X × X) → X → ℂ := fun p z =>
    K (p.1 * (1 - r)) p.2.1 z * L (p.1 * r) z p.2.2
  let B : ℝ := ((C / Real.sqrt a) / a) * ((D / Real.sqrt b) / b)
  have htime (p : ℝ × X × X) (hp : p ∈ heatPositiveTimeStrip δ T) :
      a ≤ p.1 * (1 - r) ∧ p.1 * (1 - r) ≤ T ∧ b ≤ p.1 * r ∧ p.1 * r ≤ T := by
    have ht : 0 ≤ p.1 := (hδ.trans_le hp.1).le
    refine ⟨mul_le_mul_of_nonneg_right hp.1 h1r.le, ?_,
      mul_le_mul_of_nonneg_right hp.1 hr.1.le, ?_⟩
    · exact (mul_le_of_le_one_right ht (by linarith [hr.1])).trans hp.2
    · exact (mul_le_of_le_one_right ht hr.2.le).trans hp.2
  have hm (p : ℝ × X × X) : AEStronglyMeasurable (F p) (μ.restrict S) := by
    apply Measurable.aestronglyMeasurable
    exact (hK.measurable.comp (show Measurable (fun z : X =>
      (p.1 * (1 - r), p.2.1, z)) from by fun_prop)).mul
      (hL.measurable.comp (show Measurable (fun z : X =>
        (p.1 * r, z, p.2.2)) from by fun_prop))
  have hbound (p : ℝ × X × X) (hp : p ∈ heatPositiveTimeStrip δ T) (z : X) :
      ‖F p z‖ ≤ B := by
    obtain ⟨hau, huT, hbv, hvT⟩ := htime p hp
    have hk := (hK.sup_bound _ (ha.trans_le hau) huT p.2.1 z).trans
      (heatResidualProfile_div_le hC ha hau)
    have hl := (hL.sup_bound _ (hb.trans_le hbv) hvT z p.2.2).trans
      (heatResidualProfile_div_le hD hb hbv)
    exact (norm_mul _ _).le.trans (mul_le_mul hk hl (norm_nonneg _) (by positivity))
  have hc (z : X) : ContinuousOn (fun p => F p z) (heatPositiveTimeStrip δ T) := by
    apply ContinuousOn.mul
    · exact (hKc a ha).comp (show ContinuousOn
        (fun p : ℝ × X × X => (p.1 * (1 - r), p.2.1, z))
        (heatPositiveTimeStrip δ T) from by fun_prop)
        (fun p hp => ⟨(htime p hp).1, (htime p hp).2.1⟩)
    · exact (hLc b hb).comp (show ContinuousOn
        (fun p : ℝ × X × X => (p.1 * r, z, p.2.2))
        (heatPositiveTimeStrip δ T) from by fun_prop)
        (fun p hp => ⟨(htime p hp).2.2.1, (htime p hp).2.2.2⟩)
  have hci : ContinuousOn (fun p => ∫ z in S, F p z ∂μ) (heatPositiveTimeStrip δ T) :=
    continuousOn_of_dominated (fun p _ => hm p)
      (fun p hp => Eventually.of_forall (hbound p hp))
      (integrableOn_const hfinite : IntegrableOn (fun _ : X => B) S μ)
      (Eventually.of_forall hc)
  apply hci.congr
  intro p hp
  change (∫ z, F p z ∂μ) = ∫ z in S, F p z ∂μ
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have h := htime p hp
  change K (p.1 * (1 - r)) p.2.1 z * _ = 0
  rw [hsource _ (ha.trans_le h.1) h.2.1 _ z hz, zero_mul]

end ArithCoh.Archimedean
