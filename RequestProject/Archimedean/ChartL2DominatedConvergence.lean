module

public import Mathlib

/-! Dominated convergence for actual plane L2 classes from their literal
representatives. This supplies the local strong-continuity adapter for
compact residual kernels at strictly positive times. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Archimedean

private theorem dominated_planeL2_norm_sq (f : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖f‖ ^ 2 = ∫ x : ℂ, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem tendsto_planeL2_of_dominated_representatives
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (U : ι → Lp ℂ 2 (volume : Measure ℂ)) (v : Lp ℂ 2 (volume : Measure ℂ))
    (F : ι → ℂ → ℂ) (f : ℂ → ℂ)
    (hU : ∀ i, (U i : ℂ → ℂ) =ᵐ[volume] F i)
    (hv : (v : ℂ → ℂ) =ᵐ[volume] f)
    (W : ℂ → ℝ) (hW : Integrable (fun x => W x ^ 2))
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖F i x‖ ≤ W x)
    (hvbound : ∀ᵐ x ∂volume, ‖f x‖ ≤ W x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto U l (𝓝 v) := by
  let G : ι → ℂ → ℝ := fun i x => ‖F i x - f x‖ ^ 2
  have hfm : AEStronglyMeasurable f := (Lp.aestronglyMeasurable v).congr hv
  have hm (i : ι) : AEStronglyMeasurable (G i) :=
    ((((Lp.aestronglyMeasurable (U i)).congr (hU i)).sub hfm).norm.pow 2)
  have hb : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖G i x‖ ≤ 4 * W x ^ 2 := by
    filter_upwards [hbound] with i hi
    filter_upwards [hi, hvbound] with x hx hvx
    have hn : ‖F i x - f x‖ ≤ 2 * W x :=
      (norm_sub_le _ _).trans (by linarith)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (2 * W x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = _ := by ring
  have hl : ∀ᵐ x ∂volume, Tendsto (fun i => G i x) l (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    have hc : Tendsto (fun _ : ι => f x) l (𝓝 (f x)) := tendsto_const_nhds
    simpa only [G, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((hx.sub hc).norm.pow 2)
  have hd := tendsto_integral_filter_of_dominated_convergence (fun x => 4 * W x ^ 2)
    (Eventually.of_forall hm) hb (hW.const_mul 4) hl
  have he (i : ι) : (∫ x : ℂ, G i x) = ‖U i - v‖ ^ 2 := by
    rw [dominated_planeL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U i) v, hU i, hv] with x hsub hix hvx
    simp only [G, hsub, Pi.sub_apply, hix, hvx]
  have hs : Tendsto (fun i => ‖U i - v‖ ^ 2) l (𝓝 0) := by
    simpa only [he, integral_zero] using hd
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  change Tendsto (fun i => Real.sqrt (‖U i - v‖ ^ 2)) l (𝓝 (Real.sqrt (0 : ℝ))) at hroot
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hroot

end ArithCoh.Archimedean
