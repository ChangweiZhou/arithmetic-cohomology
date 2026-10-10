import RequestProject.Parshin.short_cut_round.CanonicalMetric

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.short_cut_round
open Set Filter
open scoped Topology

def parameterThickness (t : ℝ) : ℝ := Real.log (256*t^3-27)/6
def rescalingParameter (t : ℝ) : ℝ := t^(-(3/4:ℝ))

lemma rescaling_mem (t : ℝ) (ht : 1≤t) : rescalingParameter t ∈ Icc (0:ℝ) 1 := by
  exact ⟨(Real.rpow_pos_of_pos (by linarith) _).le,
    Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)⟩

/-- Divergence of the explicit polynomial thickness expression is proved,
not supplied as another asymptotic premise. Its identification with stable thickness remains geometric. -/
theorem parameter_thickness_growth (t : ℕ→ℝ) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => parameterThickness (t n)) atTop atTop := by
  have hp : Tendsto (fun n => 256*(t n)^3) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ht).const_mul_atTop (by norm_num)
  have hq : Tendsto (fun n => 256*(t n)^3-27) atTop atTop := by
    simpa only [sub_eq_add_neg] using hp.atTop_add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-27:ℝ)) atTop (𝓝 (-27)))
  have hh := (Real.tendsto_log_atTop.comp hq).const_mul_atTop
    (by norm_num : (0:ℝ)<1/6)
  simpa [parameterThickness,div_eq_mul_inv,mul_comm] using hh

/-- Canonical shortcut, including the actual coefficient-three ratio for the
explicit polynomial thickness. All geometric modular/metric identities are visible. -/
theorem picard_canonical_ratio (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c18 cN : ℝ)
    (t h W : ℕ→ℝ) (ht : Tendsto t atTop atTop) (hmin : ∀ n, 1≤t n)
    (hS : ∀ n, 18*h n=6*parameterThickness (t n)-
      Real.log (N (rescalingParameter (t n)))+c18)
    (hNoether : ∀ n, 12*h n=W n+parameterThickness (t n)+
      delta (rescalingParameter (t n))-12*Real.log (2*Real.pi)+cN) :
    Tendsto (fun n => W n/(3*(parameterThickness (t n)+
      delta (rescalingParameter (t n))))) atTop (𝓝 1) := by
  have he : Tendsto (fun n => rescalingParameter (t n)) atTop (𝓝 0) :=
    PicardTerminalGeometry.rescaling_limit t ht
  have hm : ∀ᶠ n in atTop, rescalingParameter (t n) ∈ Icc (0:ℝ) 1 :=
    Eventually.of_forall fun n => rescaling_mem (t n) (hmin n)
  have hdef := canonical_arithmetic_limit N delta hN hpos hd c18 cN _ he hm
    h W (fun n => parameterThickness (t n)) hS hNoether
  have hdelta : Tendsto (fun n => delta (rescalingParameter (t n))) atTop (𝓝 (delta 0)) :=
    (hd 0 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨he,hm⟩)
  exact coefficient_three_ratio W _ _ _ _ hdef (parameter_thickness_growth t ht) hdelta
/-- The conditional O(1) claim assembled for the explicit Picard parameter expression.
No parameter growth is needed for this uniform bound. -/
theorem picard_canonical_bound {ι : Type*} (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c18 cN : ℝ)
    (t h W : ι→ℝ) (hmin : ∀ i, 1≤t i)
    (hS : ∀ i, 18*h i=6*parameterThickness (t i)-
      Real.log (N (rescalingParameter (t i)))+c18)
    (hNoether : ∀ i, 12*h i=W i+parameterThickness (t i)+
      delta (rescalingParameter (t i))-12*Real.log (2*Real.pi)+cN) :
    ∃ B : ℝ, ∀ i, |W i-3*(parameterThickness (t i)+
      delta (rescalingParameter (t i)))|≤B :=
  canonical_uniform_arithmetic_bound N delta hN hpos hd c18 cN
    (fun i => rescalingParameter (t i)) h W (fun i => parameterThickness (t i))
    (fun i => rescaling_mem (t i) (hmin i)) hS hNoether

end ArithCoh.Parshin.short_cut_round
