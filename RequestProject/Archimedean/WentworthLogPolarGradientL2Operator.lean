module

public import RequestProject.Archimedean.WentworthLogPolarGradientTransport

set_option autoImplicit false

/-! Strong continuity of the literal logarithmic differential on the actual
L2 Cartesian gradient pair. Together with the scalar pullback, this transports
one common original smooth approximation without assuming a weak chain rule. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ArithCoh.Archimedean.WentworthCollar

private theorem gradient_real_L2_norm_sq (μ : Measure Plane) (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ p, u p ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

variable (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip)

/-- The two actual transformed gradient representatives in the original
restricted-area L2 spaces. -/
def logGradientL2 (F : Lp ℝ 2 (volume : Measure Plane) × Lp ℝ 2 (volume : Measure Plane)) :
    Lp ℝ 2 (volume.restrict s) × Lp ℝ 2 (volume.restrict s) :=
  ((logGradient_memLp (Lp.memLp F.1) (Lp.memLp F.2) s hs hstrip).1.toLp
      (logGradientNormal F.1 F.2),
    (logGradient_memLp (Lp.memLp F.1) (Lp.memLp F.2) s hs hstrip).2.toLp
      (logGradientAngular F.1 F.2))

theorem coeFn_logGradientL2_normal
    (F : Lp ℝ 2 (volume : Measure Plane) × Lp ℝ 2 (volume : Measure Plane)) :
    (logGradientL2 s hs hstrip F).1 =ᵐ[volume.restrict s] logGradientNormal F.1 F.2 :=
  (logGradient_memLp (Lp.memLp F.1) (Lp.memLp F.2) s hs hstrip).1.coeFn_toLp

theorem coeFn_logGradientL2_angular
    (F : Lp ℝ 2 (volume : Measure Plane) × Lp ℝ 2 (volume : Measure Plane)) :
    (logGradientL2 s hs hstrip F).2 =ᵐ[volume.restrict s] logGradientAngular F.1 F.2 :=
  (logGradient_memLp (Lp.memLp F.1) (Lp.memLp F.2) s hs hstrip).2.coeFn_toLp

private theorem logGradientL2_sub
    (F G : Lp ℝ 2 (volume : Measure Plane) × Lp ℝ 2 (volume : Measure Plane)) :
    logGradientL2 s hs hstrip (F - G) =
      logGradientL2 s hs hstrip F - logGradientL2 s hs hstrip G := by
  have hx := logPullback_ae_eq s hs hstrip (Lp.coeFn_sub F.1 G.1)
  have hy := logPullback_ae_eq s hs hstrip (Lp.coeFn_sub F.2 G.2)
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [coeFn_logGradientL2_normal s hs hstrip (F - G),
      coeFn_logGradientL2_normal s hs hstrip F, coeFn_logGradientL2_normal s hs hstrip G,
      Lp.coeFn_sub (logGradientL2 s hs hstrip F).1 (logGradientL2 s hs hstrip G).1,
      hx, hy] with p hFG hF hG hsub hx hy
    change (logGradientL2 s hs hstrip (F - G)).1 p =
      ((logGradientL2 s hs hstrip F).1 - (logGradientL2 s hs hstrip G).1) p
    rw [hsub, Pi.sub_apply, hFG, hF, hG]
    change (F.1 - G.1) (logPolar p) = F.1 (logPolar p) - G.1 (logPolar p) at hx
    change (F.2 - G.2) (logPolar p) = F.2 (logPolar p) - G.2 (logPolar p) at hy
    simp only [logGradientNormal, Prod.fst_sub, Prod.snd_sub, hx, hy]
    ring
  · apply Lp.ext
    filter_upwards [coeFn_logGradientL2_angular s hs hstrip (F - G),
      coeFn_logGradientL2_angular s hs hstrip F, coeFn_logGradientL2_angular s hs hstrip G,
      Lp.coeFn_sub (logGradientL2 s hs hstrip F).2 (logGradientL2 s hs hstrip G).2,
      hx, hy] with p hFG hF hG hsub hx hy
    change (logGradientL2 s hs hstrip (F - G)).2 p =
      ((logGradientL2 s hs hstrip F).2 - (logGradientL2 s hs hstrip G).2) p
    rw [hsub, Pi.sub_apply, hFG, hF, hG]
    change (F.1 - G.1) (logPolar p) = F.1 (logPolar p) - G.1 (logPolar p) at hx
    change (F.2 - G.2) (logPolar p) = F.2 (logPolar p) - G.2 (logPolar p) at hy
    simp only [logGradientAngular, Prod.fst_sub, Prod.snd_sub, hx, hy]
    ring

/-- The actual energy estimate bounds the product L2 norm. The factor two
only compares the product's maximum norm with the quadratic energy norm. -/
theorem norm_logGradientL2_le
    (F : Lp ℝ 2 (volume : Measure Plane) × Lp ℝ 2 (volume : Measure Plane)) :
    ‖logGradientL2 s hs hstrip F‖ ≤ 2 * ‖F‖ := by
  have h := logGradient_integral_energy_le (Lp.memLp F.1) (Lp.memLp F.2) s hs hstrip
  have hn : (∫ p in s, logGradientNormal F.1 F.2 p ^ 2) =
      ‖(logGradientL2 s hs hstrip F).1‖ ^ 2 := by
    rw [gradient_real_L2_norm_sq]
    exact integral_congr_ae ((coeFn_logGradientL2_normal s hs hstrip F).symm.mono
      (fun _ hp => congrArg (fun x : ℝ => x ^ 2) hp))
  have ht : (∫ p in s, logGradientAngular F.1 F.2 p ^ 2) =
      ‖(logGradientL2 s hs hstrip F).2‖ ^ 2 := by
    rw [gradient_real_L2_norm_sq]
    exact integral_congr_ae ((coeFn_logGradientL2_angular s hs hstrip F).symm.mono
      (fun _ hp => congrArg (fun x : ℝ => x ^ 2) hp))
  rw [hn, ht, ← gradient_real_L2_norm_sq, ← gradient_real_L2_norm_sq] at h
  have hX := pow_le_pow_left₀ (norm_nonneg F.1) (norm_fst_le F) 2
  have hY := pow_le_pow_left₀ (norm_nonneg F.2) (norm_snd_le F) 2
  rw [Prod.norm_def]
  apply max_le
  · nlinarith [norm_nonneg F, norm_nonneg (logGradientL2 s hs hstrip F).1,
      sq_nonneg ‖(logGradientL2 s hs hstrip F).2‖]
  · nlinarith [norm_nonneg F, norm_nonneg (logGradientL2 s hs hstrip F).2,
      sq_nonneg ‖(logGradientL2 s hs hstrip F).1‖]

/-- Strong convergence of the original Cartesian gradients is retained by
the literal logarithmic differential, without a new convergence hypothesis. -/
theorem continuous_logGradientL2 : Continuous (logGradientL2 s hs hstrip) := by
  have h : LipschitzWith 2 (logGradientL2 s hs hstrip) :=
    LipschitzWith.of_dist_le_mul (fun F G => by
      simpa only [dist_eq_norm, ← logGradientL2_sub, NNReal.coe_ofNat] using
        norm_logGradientL2_le s hs hstrip (F - G))
  exact h.continuous

end ArithCoh.Archimedean.WentworthCollar
end
