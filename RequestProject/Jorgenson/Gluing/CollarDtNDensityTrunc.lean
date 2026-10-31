module

public import RequestProject.Jorgenson.Gluing.CollarDtNModeSpace

/-!
# Finite twisted Fourier synthesis and mode truncation in `cylSub` (gluing route, B6 density)

* `finSynth τ s V V'`: the triple `(Σₙ∈s e^{i(n+τ)θ} Vₙ(t), Σₙ∈s e^{i(n+τ)θ} V'ₙ(t),
  Σₙ∈s i(n+τ) e^{i(n+τ)θ} Vₙ(t))`; `cylinderC1_finSynth` (on any strip where `Vₙ' = V'ₙ`),
  `cylMode_finSum` (its modes are `Vₙ` for `n ∈ s`, `0` otherwise);
* `cylTrunc s p`: the mode truncation of an admissible section, `γD_cylTrunc`
  (`γD (cylTrunc s p) = twoTrunc s (γD p)`);
* `normSq_ΦVa`: `‖ΦVa p‖² = cylEnergy 1 L p + ‖γD p‖²`;
* **`normSq_ΦVa_sub_cylTrunc`** (Parseval for the tail):
  `‖ΦVa (p − cylTrunc s p)‖² = (cylEnergy 1 L p − 2π Σₙ∈s Eₙ(p)) + ‖γD p − twoTrunc s (γD p)‖²`,
  hence `tendsto_norm_ΦVa_sub_cylTrunc` (→ 0 as `s → ∞`) and `norm_ΦVa_sub_cylTrunc_le`
  (`≤ ‖ΦVa p‖` when the trace of `p` is already `s`-truncated);
* **`normSq_ΦVa_finSynth`**: for a finite synthesis with zero boundary values,
  `‖ΦVa x‖² = 2π Σₙ∈s modeEnergy (n+τ) 1 L Vₙ V'ₙ`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology MeasureTheory intervalIntegral
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.NeckTrace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Finite synthesis -/

/-- The finite twisted synthesis `(G, G_s, G_θ)` of profiles `Vₙ` (with `s`-derivatives `V'ₙ`). -/
def finSynth (τ : ℝ) (s : Finset ℤ) (V V' : ℤ → ℝ → ℂ) : CylTriple :=
  (fun t θ => ∑ n ∈ s, twChar τ n θ * V n t,
    fun t θ => ∑ n ∈ s, twChar τ n θ * V' n t,
    fun t θ => ∑ n ∈ s, (((n : ℝ) + τ : ℝ) : ℂ) * Complex.I * twChar τ n θ * V n t)

/-- **Modes of a finite twisted sum.** -/
theorem cylMode_finSum (τ : ℝ) (s : Finset ℤ) (V : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) :
    cylMode τ (fun t θ => ∑ m ∈ s, twChar τ m θ * V m t) n t = if n ∈ s then V n t else 0 := by
  classical
  set W : ℤ → ℝ → ℂ := fun m t => if m ∈ s then V m t else 0 with hW
  have e : (fun t θ => ∑ m ∈ s, twChar τ m θ * V m t) = seriesFn τ W := by
    funext t θ
    rw [seriesFn, tsum_eq_sum (s := s) (fun m hm => by simp [hW, hm])]
    exact Finset.sum_congr rfl fun m hm => by simp [hW, hm]
  have hu : Summable fun m : ℤ => if m ∈ s then ‖V m t‖ else 0 :=
    summable_of_ne_finset_zero (s := s) fun m hm => by simp [hm]
  rw [e, cylMode_series τ W hu (fun m => by simp only [hW]; split_ifs <;> simp) n]

theorem continuousOn_of_hasDerivAt_Ioo {a b : ℝ} {f f' : ℝ → ℂ}
    (h : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) : ContinuousOn f (Ioo a b) :=
  fun t ht => (h t ht).continuousAt.continuousWithinAt

/-- **Regularity of a finite synthesis** on any strip where the profiles are `C¹`. -/
theorem cylinderC1_finSynth {τ a b : ℝ} {s : Finset ℤ} {V V' : ℤ → ℝ → ℂ}
    (hV : ∀ n ∈ s, ∀ t ∈ Ioo a b, HasDerivAt (V n) (V' n t) t)
    (hV' : ∀ n ∈ s, ContinuousOn (V' n) (Ioo a b)) :
    CylinderC1 τ a b (finSynth τ s V V').1 (finSynth τ s V V').2.1 (finSynth τ s V V').2.2 where
  cont := by
    refine continuousOn_finset_sum _ fun n hn => ?_
    exact ((continuous_twChar τ n).comp continuous_snd).continuousOn.mul
      ((continuousOn_of_hasDerivAt_Ioo (hV n hn)).comp continuousOn_fst fun p hp => hp.1)
  cont_s := by
    refine continuousOn_finset_sum _ fun n hn => ?_
    exact ((continuous_twChar τ n).comp continuous_snd).continuousOn.mul
      ((hV' n hn).comp continuousOn_fst fun p hp => hp.1)
  cont_θ := by
    refine continuousOn_finset_sum _ fun n hn => ?_
    exact (continuousOn_const.mul ((continuous_twChar τ n).comp continuous_snd).continuousOn).mul
      ((continuousOn_of_hasDerivAt_Ioo (hV n hn)).comp continuousOn_fst fun p hp => hp.1)
  deriv_s t ht θ := by
    simp only [finSynth]
    exact HasDerivAt.fun_sum fun n hn => (hV n hn t ht).const_mul (twChar τ n θ)
  deriv_θ t ht θ := by
    simp only [finSynth]
    refine HasDerivAt.fun_sum fun n _ => ?_
    exact (hasDerivAt_twChar τ n θ).mul_const (V n t)
  twist t _ := by
    simp only [finSynth]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [twChar_pi]; ring

theorem cylMode_finSynth_fst (τ : ℝ) (s : Finset ℤ) (V V' : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) :
    cylMode τ (finSynth τ s V V').1 n t = if n ∈ s then V n t else 0 :=
  cylMode_finSum τ s V n t

theorem cylMode_finSynth_snd (τ : ℝ) (s : Finset ℤ) (V V' : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) :
    cylMode τ (finSynth τ s V V').2.1 n t = if n ∈ s then V' n t else 0 :=
  cylMode_finSum τ s V' n t

/-! ### The norm of `ΦVa` on the graph -/

section Norm

variable {τ L : ℝ}

/-- `‖ΦVa p‖² = cylEnergy 1 L p + ‖γD p‖²`. -/
theorem normSq_ΦVa (hL : 0 ≤ L) (p : cylSub τ L) :
    ‖ΦVa τ L p‖ ^ 2 = cylEnergy 1 L p.1.1 p.1.2.1 p.1.2.2 + ‖γD τ L p‖ ^ 2 := by
  rw [norm_sq_Va, γVa_ΦVa, ← qt_ΦVa hL 1 p, one_mul]

/-- The `n`-th mode energy (`μ = 1`) of an admissible section. -/
def modeE (p : cylSub τ L) (n : ℤ) : ℝ :=
  modeEnergy ((n : ℝ) + τ) 1 L (cylMode τ p.1.1 n) (cylMode τ p.1.2.1 n)

theorem modeEnergy_nonneg {ν L : ℝ} (hL : 0 ≤ L) (g g' : ℝ → ℂ) : 0 ≤ modeEnergy ν 1 L g g' := by
  unfold modeEnergy
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..L, ‖g' t - (ν : ℂ) * g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hL fun _ _ => by positivity
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..L, ‖g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hL fun _ _ => by positivity
  positivity

theorem modeE_nonneg (hL : 0 ≤ L) (p : cylSub τ L) (n : ℤ) : 0 ≤ modeE p n :=
  modeEnergy_nonneg hL _ _

theorem hasSum_modeE (hL : 0 ≤ L) (p : cylSub τ L) :
    HasSum (modeE p) ((2 * π)⁻¹ * cylEnergy 1 L p.1.1 p.1.2.1 p.1.2.2) := by
  obtain ⟨a, b, ha, -, -, hb, hG⟩ := cylSub_adm p
  exact hasSum_modeEnergy hG hL ha hb zero_le_one

theorem modeEnergy_zero_fun (ν L : ℝ) : modeEnergy ν 1 L (fun _ => 0) (fun _ => 0) = 0 := by
  simp [modeEnergy]

end Norm

/-! ### `ℓ²` truncation algebra -/

theorem lpTrunc_apply (s : Finset ℤ) (f : L2Z) (n : ℤ) :
    lpTrunc s f n = if n ∈ s then f n else 0 := by
  classical
  by_cases hn : n ∈ s
  · rw [if_pos hn, lpTrunc, lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem n hn fun m _ hmn => by
        simp [lp.single_apply, Ne.symm hmn]]
    simp [lp.single_apply]
  · rw [if_neg hn, lpTrunc_apply_of_notMem f hn]

theorem lpTrunc_idem (s : Finset ℤ) (f : L2Z) : lpTrunc s (lpTrunc s f) = lpTrunc s f := by
  ext n
  rw [lpTrunc_apply, lpTrunc_apply]
  split_ifs <;> rfl

theorem twoCircle_ext {φ ψ : TwoCircleTraceSpace}
    (h1 : Realify.down φ.fst = Realify.down ψ.fst) (h2 : Realify.down φ.snd = Realify.down ψ.snd) :
    φ = ψ := by
  have e1 : φ.fst = ψ.fst := h1
  have e2 : φ.snd = ψ.snd := h2
  exact WithLp.ofLp_injective 2 (Prod.ext e1 e2)

theorem twoTrunc_idem (s : Finset ℤ) (φ : TwoCircleTraceSpace) :
    twoTrunc s (twoTrunc s φ) = twoTrunc s φ :=
  twoCircle_ext (by rw [twoTrunc_fst, twoTrunc_fst, lpTrunc_idem])
    (by rw [twoTrunc_snd, twoTrunc_snd, lpTrunc_idem])

/-! ### Mode truncation of an admissible section -/

section Trunc

variable {τ L : ℝ}

theorem finSynth_mem (s : Finset ℤ) {V V' : ℤ → ℝ → ℂ} {a b : ℝ} (ha : a < 0) (haL : a < L)
    (hb0 : 0 < b) (hb : L < b) (hV : ∀ n ∈ s, ∀ t ∈ Ioo a b, HasDerivAt (V n) (V' n t) t)
    (hV' : ∀ n ∈ s, ContinuousOn (V' n) (Ioo a b)) : finSynth τ s V V' ∈ cylSub τ L :=
  mem_cylSub_iff.mpr ⟨a, b, ha, haL, hb0, hb, cylinderC1_finSynth hV hV'⟩

/-- **The mode truncation** `Σₙ∈s e^{i(n+τ)θ} gₙ(t)` of an admissible section. -/
def cylTrunc (s : Finset ℤ) (p : cylSub τ L) : cylSub τ L :=
  ⟨finSynth τ s (cylMode τ p.1.1) (cylMode τ p.1.2.1), by
    obtain ⟨a, b, ha, haL, hb0, hb, hG⟩ := cylSub_adm p
    exact finSynth_mem s ha haL hb0 hb (fun n _ t ht => hasDerivAt_cylMode hG n ht)
      (fun n _ => continuousOn_cylMode hG.cont_s n)⟩

theorem cylTrunc_coe (s : Finset ℤ) (p : cylSub τ L) :
    (cylTrunc s p : CylTriple) = finSynth τ s (cylMode τ p.1.1) (cylMode τ p.1.2.1) := rfl

theorem traceSeq_finSynth (s : Finset ℤ) (V V' : ℤ → ℝ → ℂ) (t : ℝ) (n : ℤ) :
    traceSeq τ (finSynth τ s V V').1 t n =
      if n ∈ s then (Real.sqrt (traceWeight (n + τ)) : ℂ) * V n t else 0 := by
  rw [traceSeq, cylMode_finSynth_fst]
  split_ifs <;> simp

/-- **The trace of the truncation is the truncated trace.** -/
theorem γD_cylTrunc (s : Finset ℤ) (p : cylSub τ L) :
    γD τ L (cylTrunc s p) = twoTrunc s (γD τ L p) := by
  refine twoCircle_ext ?_ ?_
  · rw [γD_fst, twoTrunc_fst, γD_fst]
    ext n
    change traceSeq τ (finSynth τ s _ _).1 0 n = _
    rw [traceSeq_finSynth, lpTrunc_apply]
    rfl
  · rw [γD_snd, twoTrunc_snd, γD_snd]
    ext n
    change traceSeq τ (finSynth τ s _ _).1 L n = _
    rw [traceSeq_finSynth, lpTrunc_apply]
    rfl

theorem cylMode_sub_of_cont {G H : ℝ → ℝ → ℂ} {t : ℝ} (hG : Continuous (G t))
    (hH : Continuous (H t)) (n : ℤ) :
    cylMode τ (G - H) n t = cylMode τ G n t - cylMode τ H n t := by
  have hu := continuous_untwist τ
  have e : (fun θ => untwist τ θ * (G - H) t θ) =
      fun θ => untwist τ θ * G t θ + (-1 : ℂ) * (untwist τ θ * H t θ) := by
    funext θ; simp only [Pi.sub_apply]; ring
  rw [cylMode, e, fourierCoeffOn_add' (k₁ := fun θ => untwist τ θ * G t θ)
    (k₂ := fun θ => (-1 : ℂ) * (untwist τ θ * H t θ)) (hu.mul hG)
    (continuous_const.mul (hu.mul hH)), fourierCoeffOn_const_mul' (fun θ => untwist τ θ * H t θ)]
  unfold cylMode; ring

/-- **Parseval for the truncation tail.** -/
theorem normSq_ΦVa_sub_cylTrunc (hL : 0 ≤ L) (s : Finset ℤ) (p : cylSub τ L) :
    ‖ΦVa τ L (p - cylTrunc s p)‖ ^ 2 =
      (cylEnergy 1 L p.1.1 p.1.2.1 p.1.2.2 - 2 * π * ∑ n ∈ s, modeE p n) +
        ‖γD τ L p - twoTrunc s (γD τ L p)‖ ^ 2 := by
  classical
  rw [normSq_ΦVa hL, map_sub, γD_cylTrunc]
  congr 1
  obtain ⟨a, b, ha, -, -, hb, hG⟩ := cylSub_adm p
  have hI := Icc_subset_strip hG hL ha hb
  have hT := cylinderC1_finSynth (τ := τ) (s := s) (fun n _ t ht => hasDerivAt_cylMode hG n ht)
    (fun n _ => continuousOn_cylMode hG.cont_s n)
  -- modes of `p - cylTrunc s p`
  have hmode : ∀ n, modeE (p - cylTrunc s p) n = if n ∈ s then 0 else modeE p n := by
    intro n
    unfold modeE
    have e1 : EqOn (cylMode τ (p - cylTrunc s p).1.1 n)
        (if n ∈ s then (fun _ => 0) else cylMode τ p.1.1 n) (Icc 0 L) := by
      intro t ht
      change cylMode τ (p.1.1 - (finSynth τ s _ _).1) n t = _
      rw [cylMode_sub_of_cont (continuous_slice hG.cont (hI ht))
        (continuous_slice hT.cont (hI ht)), cylMode_finSynth_fst]
      split_ifs <;> simp
    have e2 : EqOn (cylMode τ (p - cylTrunc s p).1.2.1 n)
        (if n ∈ s then (fun _ => 0) else cylMode τ p.1.2.1 n) (Icc 0 L) := by
      intro t ht
      change cylMode τ (p.1.2.1 - (finSynth τ s _ _).2.1) n t = _
      rw [cylMode_sub_of_cont (continuous_slice hG.cont_s (hI ht))
        (continuous_slice hT.cont_s (hI ht)), cylMode_finSynth_snd]
      split_ifs <;> simp
    rw [modeEnergy_congr hL e1 e2]
    split_ifs
    · exact modeEnergy_zero_fun _ _
    · rfl
  have h1 := hasSum_modeE hL (p - cylTrunc s p)
  have h2 := hasSum_modeE hL p
  have h3 : HasSum (fun n => if n ∈ s then modeE p n else 0) (∑ n ∈ s, modeE p n) := by
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (f := fun n => if n ∈ s then modeE p n else 0) (s := s)
      fun n hn => by simp [hn]
    convert this using 1
    exact Finset.sum_congr rfl fun n hn => by simp [hn]
  have h4 := h2.sub h3
  have e : (fun n => modeE p n - if n ∈ s then modeE p n else 0) = modeE (p - cylTrunc s p) := by
    funext n; rw [hmode]; split_ifs <;> ring
  rw [e] at h4
  have := h1.unique h4
  have hπ : (2 * π) ≠ 0 := by positivity
  field_simp at this
  linarith

theorem tendsto_norm_ΦVa_sub_cylTrunc (hL : 0 ≤ L) (p : cylSub τ L) :
    Tendsto (fun s => ‖ΦVa τ L (p - cylTrunc s p)‖) atTop (𝓝 0) := by
  have hE : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, modeE p n) atTop
      (𝓝 ((2 * π)⁻¹ * cylEnergy 1 L p.1.1 p.1.2.1 p.1.2.2)) := by
    have h := hasSum_modeE hL p
    exact h
  have hT : Tendsto (fun s => ‖γD τ L p - twoTrunc s (γD τ L p)‖) atTop (𝓝 0) := by
    have := (tendsto_twoTrunc (γD τ L p)).const_sub (γD τ L p)
    rw [sub_self] at this
    simpa using this.norm
  have hsq : Tendsto (fun s => ‖ΦVa τ L (p - cylTrunc s p)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [normSq_ΦVa_sub_cylTrunc hL]
    have := ((hE.const_mul (2 * π)).const_sub (cylEnergy 1 L p.1.1 p.1.2.1 p.1.2.2)).add
      (hT.pow 2)
    convert this using 2
    have hπ : (2 * π) ≠ 0 := by positivity
    field_simp
    ring
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

theorem norm_ΦVa_sub_cylTrunc_le (hL : 0 ≤ L) (s : Finset ℤ) (p : cylSub τ L)
    (hp : twoTrunc s (γD τ L p) = γD τ L p) :
    ‖ΦVa τ L (p - cylTrunc s p)‖ ≤ ‖ΦVa τ L p‖ := by
  have h1 := normSq_ΦVa_sub_cylTrunc hL s p
  have h2 := normSq_ΦVa hL p
  rw [hp, sub_self, norm_zero] at h1
  have h3 : 0 ≤ ∑ n ∈ s, modeE p n := Finset.sum_nonneg fun n _ => modeE_nonneg hL p n
  have h4 : ‖ΦVa τ L (p - cylTrunc s p)‖ ^ 2 ≤ ‖ΦVa τ L p‖ ^ 2 := by
    rw [h1, h2]; have := sq_nonneg ‖γD τ L p‖; nlinarith [Real.pi_pos]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4

/-- **The norm of a finite synthesis with zero boundary values.** -/
theorem normSq_ΦVa_finSynth (hL : 0 ≤ L) {s : Finset ℤ} {V V' : ℤ → ℝ → ℂ} (x : cylSub τ L)
    (hx : (x : CylTriple) = finSynth τ s V V') (h0 : ∀ n ∈ s, V n 0 = 0)
    (h1 : ∀ n ∈ s, V n L = 0) :
    ‖ΦVa τ L x‖ ^ 2 = 2 * π * ∑ n ∈ s, modeEnergy ((n : ℝ) + τ) 1 L (V n) (V' n) := by
  classical
  have hγ : γD τ L x = 0 := by
    refine twoCircle_ext ?_ ?_
    · rw [γD_fst]
      ext n
      change traceSeq τ x.1.1 0 n = 0
      rw [hx, traceSeq_finSynth]
      split_ifs with hn
      · rw [h0 n hn, mul_zero]
      · rfl
    · rw [γD_snd]
      ext n
      change traceSeq τ x.1.1 L n = 0
      rw [hx, traceSeq_finSynth]
      split_ifs with hn
      · rw [h1 n hn, mul_zero]
      · rfl
  rw [normSq_ΦVa hL, hγ, norm_zero]
  have h := hasSum_modeE hL x
  have e : modeE x = fun n => if n ∈ s then modeEnergy ((n : ℝ) + τ) 1 L (V n) (V' n) else 0 := by
    funext n
    unfold modeE
    rw [hx]
    have hf1 : cylMode τ (finSynth τ s V V').1 n = if n ∈ s then V n else fun _ => 0 := by
      funext t; rw [cylMode_finSynth_fst]; split_ifs <;> rfl
    have hf2 : cylMode τ (finSynth τ s V V').2.1 n = if n ∈ s then V' n else fun _ => 0 := by
      funext t; rw [cylMode_finSynth_snd]; split_ifs <;> rfl
    rw [hf1, hf2]
    split_ifs
    · rfl
    · exact modeEnergy_zero_fun _ _
  rw [e] at h
  have h' := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
    (f := fun n => if n ∈ s then modeEnergy ((n : ℝ) + τ) 1 L (V n) (V' n) else 0) (s := s)
    fun n hn => by simp [hn]
  have := h.unique h'
  rw [Finset.sum_congr rfl fun n hn => if_pos hn] at this
  have hπ : (2 * π) ≠ 0 := by positivity
  rw [← this, mul_inv_cancel_left₀ hπ]
  ring

end Trunc

end ArithCoh.Jorgenson.Gluing.CollarDtN
