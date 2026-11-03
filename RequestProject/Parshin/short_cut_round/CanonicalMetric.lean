import RequestProject.Parshin.PicardTerminalGeometry.Asymptotics

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.short_cut_round
open Set Filter
open scoped Topology

/-- Direct primitive weight-18 profile; no period determinant or chi9 presentation. -/
def canonicalProfile (N delta : ℝ→ℝ) (c18 cN x : ℝ) : ℝ :=
  12*Real.log (2*Real.pi)-(2/3)*Real.log (N x)-4*delta x+(2/3)*c18-cN

theorem primitive_noether_identity (h W D delta logNorm c18 cN : ℝ)
    (hS : 18*h=6*D-logNorm+c18)
    (hN : 12*h=W+D+delta-12*Real.log (2*Real.pi)+cN) :
    W-3*(D+delta)=12*Real.log (2*Real.pi)-(2/3)*logNorm-4*delta+(2/3)*c18-cN := by
  linarith

/-- The new profile agrees with the older one when the norm is squared and
its section convention constant doubled. This is an algebraic comparison only. -/
lemma squared_norm_profile (P delta : ℝ→ℝ) (c9 cN x : ℝ) :
    canonicalProfile (fun e => (PicardXLG.sectionNorm e (P e))^2) delta (2*c9) cN x=
      PicardTerminalGeometry.terminalProfile P delta c9 cN x := by
  unfold canonicalProfile PicardTerminalGeometry.terminalProfile
  rw [Real.log_pow]
  ring

lemma canonical_profile_continuous (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c18 cN : ℝ) :
    ContinuousOn (canonicalProfile N delta c18 cN) (Icc (0:ℝ) 1) := by
  have hl := hN.log (fun x hx => (hpos x hx).ne')
  unfold canonicalProfile
  fun_prop

theorem canonical_compact_bound (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c18 cN : ℝ) :
    ∃ B : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |canonicalProfile N delta c18 cN x|≤B := by
  have hc := (canonical_profile_continuous N delta hN hpos hd c18 cN).abs
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hc
  exact ⟨_,hmax⟩

/-- Compactness produces a positive minimum and a delta minimum, without supplied walls. -/
theorem canonical_positive_minima (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) :
    ∃ m md : ℝ, 0<m ∧ ∀ x ∈ Icc (0:ℝ) 1, m≤N x ∧ md≤delta x := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hN
  obtain ⟨y,hy,hdmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hd
  exact ⟨N x,delta y,hpos x hx,fun z hz => ⟨hmin hz,hdmin hz⟩⟩

lemma canonical_upper_from_minima (N delta : ℝ→ℝ) (m md c18 cN x : ℝ)
    (hm : 0<m) (hN : m≤N x) (hd : md≤delta x) :
    canonicalProfile N delta c18 cN x≤
      12*Real.log (2*Real.pi)-(2/3)*Real.log m-4*md+(2/3)*c18-cN := by
  have hl := Real.log_le_log hm hN
  unfold canonicalProfile
  linarith

theorem canonical_profile_limit (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c18 cN : ℝ)
    (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hmem : ∀ᶠ n in atTop, e n ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => canonicalProfile N delta c18 cN (e n)) atTop
      (𝓝 (canonicalProfile N delta c18 cN 0)) := by
  exact ((canonical_profile_continuous N delta hN hpos hd c18 cN) 0 (by simp)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨he,hmem⟩)

/-- Primitive section-degree and Noether formulas remain explicit, uninstantiated inputs. -/
theorem canonical_arithmetic_limit (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c18 cN : ℝ)
    (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hmem : ∀ᶠ n in atTop, e n ∈ Icc (0:ℝ) 1)
    (h W D : ℕ→ℝ)
    (hS : ∀ n, 18*h n=6*D n-Real.log (N (e n))+c18)
    (hNoether : ∀ n, 12*h n=W n+D n+delta (e n)-12*Real.log (2*Real.pi)+cN) :
    Tendsto (fun n => W n-3*(D n+delta (e n))) atTop
      (𝓝 (canonicalProfile N delta c18 cN 0)) := by
  apply (canonical_profile_limit N delta hN hpos hd c18 cN e he hmem).congr'
  exact Eventually.of_forall fun n =>
    (primitive_noether_identity (h n) (W n) (D n) (delta (e n)) _ c18 cN
      (hS n) (hNoether n)).symm

/-- A finite defect and convergent delta yield the exact coefficient-three ratio;
this does not confuse W/[3(D+delta)] with W/D. -/
theorem coefficient_three_ratio (W D delta : ℕ→ℝ) (a b : ℝ)
    (hdef : Tendsto (fun n => W n-3*(D n+delta n)) atTop (𝓝 a))
    (hD : Tendsto D atTop atTop) (hd : Tendsto delta atTop (𝓝 b)) :
    Tendsto (fun n => W n/(3*(D n+delta n))) atTop (𝓝 1) := by
  have hT : Tendsto (fun n => 3*(D n+delta n)) atTop atTop :=
    (hD.atTop_add hd).const_mul_atTop (by norm_num)
  exact PicardTerminalGeometry.ratio_from_defect_limit W _ a hdef hT
/-- Uniform arithmetic defect bound over any parameter set, without an asymptotic
or boundedness assumption on the parameter set itself. -/
theorem canonical_uniform_arithmetic_bound {ι : Type*} (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Icc (0:ℝ) 1)) (c18 cN : ℝ)
    (e h W D : ι→ℝ) (hm : ∀ i, e i ∈ Icc (0:ℝ) 1)
    (hS : ∀ i, 18*h i=6*D i-Real.log (N (e i))+c18)
    (hNoether : ∀ i, 12*h i=W i+D i+delta (e i)-12*Real.log (2*Real.pi)+cN) :
    ∃ B : ℝ, ∀ i, |W i-3*(D i+delta (e i))|≤B := by
  obtain ⟨B,hB⟩ := canonical_compact_bound N delta hN hpos hd c18 cN
  refine ⟨B,fun i => ?_⟩
  rw [primitive_noether_identity (h i) (W i) (D i) (delta (e i)) _ c18 cN
    (hS i) (hNoether i)]
  exact hB (e i) (hm i)

end ArithCoh.Parshin.short_cut_round
