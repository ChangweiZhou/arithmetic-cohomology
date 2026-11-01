module

public import RequestProject.Jorgenson.Degeneration.FayVectorCauchy

/-! # Scalar holomorphy gives Banach-valued holomorphy on the pole circle

For a norm-continuous family of bounded continuous functions, pointwise scalar
holomorphy implies holomorphy in the Banach norm. The proof uses the actual
vector-valued Cauchy integral and scalar evaluation; no uniform derivative or
Banach-valued holomorphy is supplied as a hypothesis.
-/

@[expose] public noncomputable section

open Set Topology Complex
open scoped BoundedContinuousFunction ENNReal NNReal

namespace ArithCoh.Jorgenson.Degeneration.Fay

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem circleIntegral_map (L : E →L[ℂ] F) (f : ℂ → E) (c : ℂ) (R : ℝ)
    (hf : CircleIntegrable f c R) :
    (∮ z in C(c, R), L (f z)) = L (∮ z in C(c, R), f z) := by
  unfold circleIntegral
  simp_rw [← L.map_smul]
  exact L.intervalIntegral_comp_comm hf.out

variable {K : Type w} [TopologicalSpace K]

theorem boundedFamily_cauchy_formula (f : ℂ → K →ᵇ ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall c R))
    (hs : ∀ t, DifferentiableOn ℂ (fun z => f z t) (Metric.closedBall c R))
    {z : ℂ} (hz : z ∈ Metric.ball c R) :
    (2 * Real.pi * I : ℂ)⁻¹ • (∮ ζ in C(c, R), (ζ - z)⁻¹ • f ζ) = f z := by
  have hn (ζ : ℂ) (hζ : ζ ∈ Metric.sphere c R) : ζ - z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    subst ζ
    have h₁ := Metric.mem_sphere.mp hζ
    have h₂ := Metric.mem_ball.mp hz
    linarith
  have hInv : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (Metric.sphere c R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hn
  have hc : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • f ζ) c R :=
    (hInv.smul (hf.mono Metric.sphere_subset_closedBall)).circleIntegrable hR.le
  apply BoundedContinuousFunction.ext
  intro t
  let L : (K →ᵇ ℂ) →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ t
  change L ((2 * Real.pi * I : ℂ)⁻¹ • (∮ ζ in C(c, R), (ζ - z)⁻¹ • f ζ)) = f z t
  rw [map_smul, ← circleIntegral_map L _ c R hc]
  simp_rw [map_smul]
  have hd : DiffContOnCl ℂ (fun ζ => f ζ t) (Metric.ball c R) :=
    ((hs t).mono Metric.closure_ball_subset_closedBall).diffContOnCl
  exact hd.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz

theorem boundedFamily_holomorphic_ball (f : ℂ → K →ᵇ ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall c R))
    (hs : ∀ t, DifferentiableOn ℂ (fun z => f z t) (Metric.closedBall c R)) :
    DifferentiableOn ℂ f (Metric.ball c R) := by
  have hc := (hf.mono Metric.sphere_subset_closedBall).circleIntegrable hR.le
  have hp := hasFPowerSeriesOn_cauchy_integral (R := (⟨R, hR.le⟩ : ℝ≥0)) hc hR
  have hd : DifferentiableOn ℂ
      (fun z => (2 * Real.pi * I : ℂ)⁻¹ • (∮ ζ in C(c, R), (ζ - z)⁻¹ • f ζ))
      (Metric.ball c R) := by
    simpa only [Metric.eball_coe] using hp.analyticOnNhd.differentiableOn
  apply hd.congr
  intro z hz
  exact (boundedFamily_cauchy_formula f c R hR hf hs hz).symm

/-- Only scalar holomorphy and norm continuity are needed for the fixed
compact-parameter kernel to be a Banach-valued holomorphic differential. -/
theorem boundedFamily_holomorphic_open (f : ℂ → K →ᵇ ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hs : ∀ t, DifferentiableOn ℂ (fun z => f z t) U) :
    DifferentiableOn ℂ f U := by
  intro z hz
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU z hz
  have hclosed : Metric.closedBall z (R / 2) ⊆ U := by
    intro w hw
    apply hsub
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hR))
  have hd := boundedFamily_holomorphic_ball f z (R / 2) (half_pos hR)
    (hf.mono hclosed) (fun t => (hs t).mono hclosed)
  exact (hd.differentiableAt (Metric.ball_mem_nhds z (half_pos hR))).differentiableWithinAt

end ArithCoh.Jorgenson.Degeneration.Fay
