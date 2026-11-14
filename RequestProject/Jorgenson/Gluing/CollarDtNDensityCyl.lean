module

public import RequestProject.Jorgenson.Gluing.CollarDtNDensityTrunc
public import RequestProject.Jorgenson.Gluing.CollarDtNDensityProfile

/-!
# `H¹₀`-density on the flat cylinder (gluing route, B6 density)

For `0 < L` and `w ∈ Va τ L` with `γVa w = 0`:

* `exists_zeroTrace_finSynth_near`: `w` is approximated by **finite syntheses with zero boundary
  values** (graph approximation, mode truncation `cylTrunc`, and subtraction of the explicit
  minimizer lifting the truncated trace, `exists_cylSub_twoTrunc`, with its uniform bound);
* **`exists_smooth_finSynth_near`**: `w` is approximated by `ΦVa y`, `y` a finite synthesis
  `Σₙ∈s e^{i(n+τ)θ} ψₙ(t)` of **smooth profiles vanishing outside `(δ, L − δ)`**
  (`exists_smooth_profile` mode by mode, `normSq_ΦVa_finSynth`, `modeEnergy_le_of`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory intervalIntegral
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.NeckTrace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

variable {τ L : ℝ}

theorem finSynth_sub (s : Finset ℤ) (V V' W W' : ℤ → ℝ → ℂ) :
    finSynth τ s V V' - finSynth τ s W W' =
      finSynth τ s (fun n t => V n t - W n t) (fun n t => V' n t - W' n t) := by
  simp only [finSynth, Prod.mk_sub_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext t θ <;>
    simp only [Pi.sub_apply, ← Finset.sum_sub_distrib] <;>
    exact Finset.sum_congr rfl fun n _ => by ring

theorem norm_add_add_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

theorem two_pi_card_mul_lt (c E : ℝ) (hc : 0 ≤ c) (hE : 0 < E) :
    2 * π * (c * (E / (2 * π * (c + 1)))) < E := by
  have hπ : 0 < 2 * π := by positivity
  have hc1 : 0 < c + 1 := by linarith
  rw [show 2 * π * (c * (E / (2 * π * (c + 1)))) = E * (c / (c + 1)) by field_simp]
  have : c / (c + 1) < 1 := by rw [div_lt_one hc1]; linarith
  nlinarith

theorem norm_γVa_le (u : Va τ L) : ‖γVa τ L u‖ ≤ ‖u‖ := by
  have h := norm_sq_Va τ L u
  have hq : 0 ≤ qVa τ L u u := by rw [qVa_apply]; exact real_inner_self_nonneg
  have hm : 0 ≤ mVa τ L u u := by rw [mVa_apply]; exact real_inner_self_nonneg
  have : ‖γVa τ L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem exists_ΦVa_near (w : Va τ L) {η : ℝ} (hη : 0 < η) : ∃ p : cylSub τ L, ‖w - ΦVa τ L p‖ < η := by
  have hw : (w : KSpace τ L) ∈ closure (Set.range (Φ τ L)) := by
    have h2 : (w : KSpace τ L) ∈ ((LinearMap.range (Φ τ L)).topologicalClosure : Set _) := w.2
    rwa [Submodule.topologicalClosure_coe, LinearMap.coe_range] at h2
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp hw η hη
  refine ⟨p, ?_⟩
  rw [dist_eq_norm] at hp
  exact hp

/-- The uniform lifting of truncated traces (`exists_cylSub_twoTrunc` with `μ = 1`). -/
theorem exists_lift_twoTrunc (hL : 0 < L) (s : Finset ℤ) (φ : TwoCircleTraceSpace) :
    ∃ ℓ : cylSub τ L, γD τ L ℓ = twoTrunc s φ ∧
      ‖ΦVa τ L ℓ‖ ≤ (4 * π * |annulusOpBound 1 L| + 1) * ‖twoTrunc s φ‖ := by
  set C := annulusOpBound 1 L
  set D := 4 * π * |C| + 1 with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg C; have := Real.pi_pos; nlinarith
  obtain ⟨p, hγ, hE⟩ := exists_cylSub_twoTrunc (τ := τ) hL one_pos s φ
  set ψ := twoTrunc s φ
  refine ⟨p, hγ, ?_⟩
  have hQ := abs_annulusModeQuad_le τ one_pos hL ψ
  have hn := norm_sq_Va τ L (ΦVa τ L p)
  rw [γVa_ΦVa, hγ] at hn
  rw [one_mul] at hE
  have hx2 : ‖ΦVa τ L p‖ ^ 2 ≤ D * ‖ψ‖ ^ 2 := by
    rw [hn, hE, hD]
    have h1 : 2 * π * annulusModeQuad τ 1 L ψ ≤ 2 * π * (2 * |C| * ‖ψ‖ ^ 2) := by
      have : annulusModeQuad τ 1 L ψ ≤ 2 * |C| * ‖ψ‖ ^ 2 := by
        have := le_abs_self (annulusModeQuad τ 1 L ψ)
        have := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ‖ψ‖)
        nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have hx2' : ‖ΦVa τ L p‖ ^ 2 ≤ (D * ‖ψ‖) ^ 2 := by
    have := sq_nonneg ‖ψ‖
    have : D * 1 ≤ D * D := mul_le_mul_of_nonneg_left hD1 (by linarith)
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hx2'

/-- **Zero-trace elements are limits of zero-boundary finite syntheses.** -/
theorem exists_zeroTrace_finSynth_near (hL : 0 < L) (w : Va τ L) (hw : γVa τ L w = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (x : cylSub τ L) (s : Finset ℤ) (V V' : ℤ → ℝ → ℂ) (a b : ℝ), a < 0 ∧ L < b ∧
      (∀ n ∈ s, ∀ t ∈ Ioo a b, HasDerivAt (V n) (V' n t) t) ∧
      (∀ n ∈ s, ContinuousOn (V' n) (Ioo a b)) ∧ (∀ n ∈ s, V n 0 = 0 ∧ V n L = 0) ∧
      (x : CylTriple) = finSynth τ s V V' ∧ ‖w - ΦVa τ L x‖ < ε := by
  classical
  set D := 4 * π * |annulusOpBound 1 L| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  set η := ε / (4 * D + 3) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨p, hp⟩ := exists_ΦVa_near w hη0
  have hγp : ‖γD τ L p‖ < η := by
    have := norm_γVa_le (ΦVa τ L p - w)
    rw [map_sub, hw, sub_zero, γVa_ΦVa, norm_sub_rev] at this
    linarith
  obtain ⟨s, hs1, hs2⟩ := (((tendsto_norm_ΦVa_sub_cylTrunc hL.le p).eventually
    (gt_mem_nhds hη0)).and ((tendsto_twoTrunc (γD τ L p)).eventually
      (Metric.ball_mem_nhds _ hη0))).exists
  rw [dist_eq_norm] at hs2
  obtain ⟨ℓ, hℓγ, hℓ⟩ := exists_lift_twoTrunc (τ := τ) hL s (γD τ L p)
  have hψ : ‖twoTrunc s (γD τ L p)‖ < 2 * η := by
    have := norm_le_insert' (twoTrunc s (γD τ L p)) (γD τ L p)
    calc ‖twoTrunc s (γD τ L p)‖ ≤ ‖γD τ L p‖ + ‖twoTrunc s (γD τ L p) - γD τ L p‖ := by
          calc _ = ‖γD τ L p + (twoTrunc s (γD τ L p) - γD τ L p)‖ := by rw [add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
      _ < 2 * η := by linarith
  have hℓ' : ‖ΦVa τ L ℓ‖ ≤ D * (2 * η) :=
    hℓ.trans (mul_le_mul_of_nonneg_left hψ.le hD0)
  have hℓT : ‖ΦVa τ L (ℓ - cylTrunc s ℓ)‖ ≤ ‖ΦVa τ L ℓ‖ :=
    norm_ΦVa_sub_cylTrunc_le hL.le s ℓ (by rw [hℓγ, twoTrunc_idem])
  set x := cylTrunc s p - cylTrunc s ℓ with hx
  obtain ⟨a, b, ha, -, -, hb, hG, hH⟩ := (cylSub_adm p).common (cylSub_adm ℓ)
  have hγx : γD τ L x = 0 := by
    rw [hx, map_sub, γD_cylTrunc, γD_cylTrunc, hℓγ, twoTrunc_idem, sub_self]
  refine ⟨x, s, fun n t => cylMode τ p.1.1 n t - cylMode τ ℓ.1.1 n t,
    fun n t => cylMode τ p.1.2.1 n t - cylMode τ ℓ.1.2.1 n t, a, b, ha, hb,
    fun n _ t ht => (hasDerivAt_cylMode hG n ht).sub (hasDerivAt_cylMode hH n ht),
    fun n _ => (continuousOn_cylMode hG.cont_s n).sub (continuousOn_cylMode hH.cont_s n),
    ?_, ?_, ?_⟩
  · have hxe : (x : CylTriple) = finSynth τ s (fun n t => cylMode τ p.1.1 n t - cylMode τ ℓ.1.1 n t)
        (fun n t => cylMode τ p.1.2.1 n t - cylMode τ ℓ.1.2.1 n t) := by
      rw [hx, Submodule.coe_sub, cylTrunc_coe, cylTrunc_coe, finSynth_sub]
    intro n hn
    have h0 := modeValue_γD_fst x n
    have h1 := modeValue_γD_snd x n
    rw [hγx] at h0 h1
    rw [hxe, cylMode_finSynth_fst, if_pos hn] at h0 h1
    refine ⟨h0.symm.trans ?_, h1.symm.trans ?_⟩ <;> simp [modeValue] <;> exact Or.inl rfl
  · rw [hx, Submodule.coe_sub, cylTrunc_coe, cylTrunc_coe, finSynth_sub]
  · have e : w - ΦVa τ L x = (w - ΦVa τ L p) + ΦVa τ L (p - cylTrunc s p) +
        ΦVa τ L ℓ - ΦVa τ L (ℓ - cylTrunc s ℓ) := by
      rw [hx]; simp only [map_sub]; abel
    rw [e]
    refine lt_of_le_of_lt (norm_add_add_sub_le _ _ _ _) ?_
    have := hℓT.trans hℓ'
    have e2 : η * (4 * D + 3) = ε := by rw [hη]; field_simp
    nlinarith

/-- A common positive lower bound on a finite set. -/
theorem exists_pos_le_of_finset (s : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ n ∈ s, 0 < f n) :
    ∃ δ > 0, ∀ n ∈ s, δ ≤ f n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun n hn => hf n (Finset.mem_insert_of_mem hn)
    refine ⟨min (f a) δ, lt_min (hf a (Finset.mem_insert_self a s)) hδ, fun n hn => ?_⟩
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h n hn)

/-- **Zero-trace elements are limits of smooth finite syntheses supported inside `(0, L)`.** -/
theorem exists_smooth_finSynth_near (hL : 0 < L) (w : Va τ L) (hw : γVa τ L w = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (δ : ℝ), 0 < δ ∧ (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      (∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0) ∧
      ∃ y : cylSub τ L, (y : CylTriple) = finSynth τ s ψ (fun n => deriv (ψ n)) ∧
        ‖w - ΦVa τ L y‖ < ε := by
  classical
  obtain ⟨x, s, V, V', a, b, ha, hb, hV, hV', hV0, hx, hwx⟩ :=
    exists_zeroTrace_finSynth_near hL w hw (half_pos hε)
  set η : ℝ := (ε / 2) ^ 2 / (2 * π * ((s.card : ℝ) + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hprof : ∀ n, ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ (∃ δ > 0, ∀ t, t ∉ Ioo δ (L - δ) → ψ t = 0) ∧
      (n ∈ s → modeEnergy ((n : ℝ) + τ) 1 L (fun t => V n t - ψ t)
        (fun t => V' n t - deriv ψ t) ≤ η) := by
    intro n
    by_cases hn : n ∈ s
    · set c : ℝ := ((n : ℝ) + τ) ^ 2 / 2 + 3 / 2 with hc
      have hc0 : 0 < c := by positivity
      obtain ⟨ψ, hψs, hψ0, hψ1, hψ2⟩ := exists_smooth_profile hL ha hb (hV n hn) (hV' n hn)
        (hV0 n hn).1 (hV0 n hn).2 (ε := η / c) (by positivity)
      refine ⟨ψ, hψs, hψ0, fun _ => ?_⟩
      have hI0 : Icc 0 L ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hVc : ContinuousOn (V n) (Icc 0 L) :=
        fun t ht => (hV n hn t (hI0 ht)).continuousAt.continuousWithinAt
      refine (modeEnergy_le_of hL.le (hVc.sub hψs.continuous.continuousOn)
        (((hV' n hn).mono hI0).sub (hψs.continuous_deriv (by simp)).continuousOn)).trans ?_
      have e : 1 / 2 * (η / c) + (((n : ℝ) + τ) ^ 2 / 2 + 1) * (η / c) = η := by
        rw [hc]; field_simp; ring
      calc _ ≤ 1 / 2 * (η / c) + (((n : ℝ) + τ) ^ 2 / 2 + 1) * (η / c) := by gcongr
        _ = η := e
    · exact ⟨0, contDiff_const, ⟨1, one_pos, fun _ _ => rfl⟩, fun h => absurd h hn⟩
  choose ψ hψs hψ0 hψE using hprof
  choose δf hδf hδ0 using hψ0
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_finset s δf fun n _ => hδf n
  -- a common `δ` for the modes in `s`; the others are replaced by `0`
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : ℤ → ℝ → ℂ, ψ' = fun n => if n ∈ s then ψ n else 0 := ⟨_, rfl⟩
  have hψ's : ∀ n, ContDiff ℝ ∞ (ψ' n) := fun n => by
    simp only [hψ']; split_ifs
    · exact hψs n
    · exact contDiff_const
  have hψ'0 : ∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ' n t = 0 := fun n t ht => by
    simp only [hψ']
    split_ifs with hn
    · exact hδ0 n t fun h => ht ⟨lt_of_le_of_lt (hδle n hn) h.1,
        lt_of_lt_of_le h.2 (by linarith [hδle n hn])⟩
    · rfl
  have hfin : finSynth τ s ψ' (fun n => deriv (ψ' n)) = finSynth τ s ψ (fun n => deriv (ψ n)) := by
    simp only [finSynth]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext t θ <;>
      exact Finset.sum_congr rfl fun n hn => by simp [hψ', hn]
  have hy : finSynth τ s ψ' (fun n => deriv (ψ' n)) ∈ cylSub τ L :=
    finSynth_mem s (a := -1) (b := L + 1) (by norm_num) (by linarith) (by linarith) (by linarith)
      (fun n _ t _ => ((hψ's n).differentiable (by simp) t).hasDerivAt)
      (fun n _ => ((hψ's n).continuous_deriv (by simp)).continuousOn)
  obtain ⟨y, hyc⟩ : ∃ y : cylSub τ L, (y : CylTriple) = finSynth τ s ψ' (fun n => deriv (ψ' n)) :=
    ⟨⟨_, hy⟩, rfl⟩
  refine ⟨s, ψ', δ, hδ, hψ's, hψ'0, y, hyc, ?_⟩
  have hxy : ((x - y : cylSub τ L) : CylTriple) =
      finSynth τ s (fun n t => V n t - ψ n t) (fun n t => V' n t - deriv (ψ n) t) := by
    rw [Submodule.coe_sub, hx]
    rw [hyc, hfin, finSynth_sub]
  have h0 : ∀ n ∈ s, V n 0 - ψ n 0 = 0 := fun n hn => by
    rw [(hV0 n hn).1, hδ0 n 0 fun h => by linarith [h.1, hδf n], sub_zero]
  have h1 : ∀ n ∈ s, V n L - ψ n L = 0 := fun n hn => by
    rw [(hV0 n hn).2, hδ0 n L fun h => by linarith [h.2, hδf n], sub_zero]
  have hn2 := normSq_ΦVa_finSynth hL.le (x - y) hxy h0 h1
  have hsum : ∑ n ∈ s, modeEnergy ((n : ℝ) + τ) 1 L (fun t => V n t - ψ n t)
      (fun t => V' n t - deriv (ψ n) t) ≤ s.card * η := by
    have := Finset.sum_le_sum fun n hn => hψE n hn
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hsq : ‖ΦVa τ L (x - y)‖ ^ 2 < (ε / 2) ^ 2 := by
    rw [hn2]
    have hπ : 0 < 2 * π := by positivity
    calc 2 * π * _ ≤ 2 * π * (s.card * η) := mul_le_mul_of_nonneg_left hsum hπ.le
      _ < (ε / 2) ^ 2 := by
          rw [hη]; exact two_pi_card_mul_lt _ _ (Nat.cast_nonneg _) (by positivity)
  have hlt : ‖ΦVa τ L (x - y)‖ < ε / 2 :=
    (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  calc ‖w - ΦVa τ L y‖ = ‖(w - ΦVa τ L x) + ΦVa τ L (x - y)‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖w - ΦVa τ L x‖ + ‖ΦVa τ L (x - y)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hwx hlt
    _ = ε := by ring

end ArithCoh.Jorgenson.Gluing.CollarDtN
