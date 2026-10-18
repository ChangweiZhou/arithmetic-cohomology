module

public import RequestProject.Archimedean.WentworthLogPolarL2Pullback

set_option autoImplicit false

/-! The bounded map on the original real L2 equivalence classes is the literal
nonlinear logarithmic pullback. This is the continuity needed for the common
smooth approximating sequence in the weak coordinate chain rule. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ArithCoh.Archimedean.WentworthCollar

private theorem real_plane_L2_norm_sq (μ : Measure Plane) (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ p, u p ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

variable (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip)
  (a : ℝ) (ha : ∀ p ∈ s, a ≤ p.1)

/-- The equivalence class of the original representative composed with the
actual logarithmic chart. Nonsingularity has already been proved. -/
def logPullbackL2 (u : Lp ℝ 2 (volume : Measure Plane)) :
    Lp ℝ 2 (volume.restrict s) :=
  (logPullback_memLp_on_strip (Lp.memLp u) s hs hstrip a ha).toLp (logPullback u)

theorem coeFn_logPullbackL2 (u : Lp ℝ 2 (volume : Measure Plane)) :
    logPullbackL2 s hs hstrip a ha u =ᵐ[volume.restrict s] logPullback u :=
  (logPullback_memLp_on_strip (Lp.memLp u) s hs hstrip a ha).coeFn_toLp

theorem logPullbackL2_add (u v : Lp ℝ 2 (volume : Measure Plane)) :
    logPullbackL2 s hs hstrip a ha (u + v) =
      logPullbackL2 s hs hstrip a ha u + logPullbackL2 s hs hstrip a ha v := by
  apply Lp.ext
  have h := logPullback_ae_eq s hs hstrip (Lp.coeFn_add u v)
  filter_upwards [coeFn_logPullbackL2 s hs hstrip a ha (u + v),
    coeFn_logPullbackL2 s hs hstrip a ha u,
    coeFn_logPullbackL2 s hs hstrip a ha v,
    Lp.coeFn_add (logPullbackL2 s hs hstrip a ha u)
      (logPullbackL2 s hs hstrip a ha v), h] with p hsum hu hv hadd hp
  simpa only [hadd, Pi.add_apply, hsum, hu, hv, logPullback, Pi.add_apply] using hp

theorem logPullbackL2_smul (c : ℝ) (u : Lp ℝ 2 (volume : Measure Plane)) :
    logPullbackL2 s hs hstrip a ha (c • u) = c • logPullbackL2 s hs hstrip a ha u := by
  apply Lp.ext
  have h := logPullback_ae_eq s hs hstrip (Lp.coeFn_smul c u)
  filter_upwards [coeFn_logPullbackL2 s hs hstrip a ha (c • u),
    coeFn_logPullbackL2 s hs hstrip a ha u,
    Lp.coeFn_smul c (logPullbackL2 s hs hstrip a ha u), h] with p hcu hu hsmul hp
  simpa only [hsmul, Pi.smul_apply, hcu, hu, logPullback, Pi.smul_apply] using hp

/-- The actual Jacobian estimate gives the operator's precise radial bound. -/
theorem norm_logPullbackL2_le (u : Lp ℝ 2 (volume : Measure Plane)) :
    ‖logPullbackL2 s hs hstrip a ha u‖ ≤ Real.exp (-a) * ‖u‖ := by
  have h := logPullback_sq_integral_le (Lp.memLp u) s hs hstrip a ha
  have he : (∫ p in s, logPullback u p ^ 2) =
      ‖logPullbackL2 s hs hstrip a ha u‖ ^ 2 := by
    rw [real_plane_L2_norm_sq]
    exact integral_congr_ae ((coeFn_logPullbackL2 s hs hstrip a ha u).symm.mono
      (fun _ hp => congrArg (fun x : ℝ => x ^ 2) hp))
  rw [he, ← real_plane_L2_norm_sq] at h
  have hexp : Real.exp (-2 * a) = Real.exp (-a) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at h
  nlinarith [norm_nonneg (logPullbackL2 s hs hstrip a ha u), norm_nonneg u,
    mul_nonneg (Real.exp_pos (-a)).le (norm_nonneg u)]

/-- Genuine continuous logarithmic pullback on the original L2 spaces. -/
def logPullbackL2Continuous :
    Lp ℝ 2 (volume : Measure Plane) →L[ℝ] Lp ℝ 2 (volume.restrict s) :=
  LinearMap.mkContinuous
    { toFun := logPullbackL2 s hs hstrip a ha
      map_add' := logPullbackL2_add s hs hstrip a ha
      map_smul' := logPullbackL2_smul s hs hstrip a ha }
    (Real.exp (-a)) (norm_logPullbackL2_le s hs hstrip a ha)

/-- Strong convergence of the original data survives the actual nonlinear
coordinate change, with no additional pullback convergence premise. -/
theorem tendsto_logPullbackL2 {ι : Type*} {l : Filter ι}
    {u : ι → Lp ℝ 2 (volume : Measure Plane)}
    {v : Lp ℝ 2 (volume : Measure Plane)} (h : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => logPullbackL2 s hs hstrip a ha (u i)) l
      (𝓝 (logPullbackL2 s hs hstrip a ha v)) :=
  (logPullbackL2Continuous s hs hstrip a ha).continuous.continuousAt.tendsto.comp h

end ArithCoh.Archimedean.WentworthCollar
end
