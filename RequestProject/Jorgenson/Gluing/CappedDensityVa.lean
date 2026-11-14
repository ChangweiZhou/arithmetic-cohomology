module

public import RequestProject.Jorgenson.Gluing.CollarDtNDensityChart

/-!
# Capped density, part 1: approximation in `Va` with a trace defect (T5, capped side)

Two cylinder-level facts for the local `H¹₀` density of the cap pair:

* `ΦVa_eq_of_fst`: two admissible triples with the same first component (everywhere) have the
  same image in `Va` (the derivative components agree by uniqueness of derivatives);
* **`exists_smooth_finSynth_near_trace`**: every `p ∈ cylSub τ L` is within
  `2 D_L ‖γD p‖ + η` of a smooth finite synthesis supported inside `(0, L)` (`D_L = liftConst L`,
  the uniform lifting constant of truncated traces): subtract the truncations of `p` and of a lift
  of its truncated trace (`exists_lift_twoTrunc`), then approximate the zero-trace difference
  (`exists_smooth_finSynth_near`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.NeckTrace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

variable {τ L : ℝ}

/-- **`ΦVa` only sees the first component** (the derivative components are determined by it). -/
theorem ΦVa_eq_of_fst (hL : 0 ≤ L) (p q : cylSub τ L) (h : ∀ t θ, p.1.1 t θ = q.1.1 t θ) :
    ΦVa τ L p = ΦVa τ L q := by
  obtain ⟨a, b, ha, -, -, hb, hG, hH⟩ := (cylSub_adm p).common (cylSub_adm q)
  refine ΦVa_eq_of_eqOn hL p q fun t ht θ => ⟨h t θ, ?_, ?_⟩
  · have htm : t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hG.deriv_s t htm θ
    have h2 := hH.deriv_s t htm θ
    have e : (fun s => p.1.1 s θ) = fun s => q.1.1 s θ := funext fun s => h s θ
    rw [e] at h1
    exact h1.unique h2
  · have htm : t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hG.deriv_θ t htm θ
    have h2 := hH.deriv_θ t htm θ
    have e : p.1.1 t = q.1.1 t := funext fun θ => h t θ
    rw [e] at h1
    exact h1.unique h2

/-- The uniform lifting constant of truncated traces on the cylinder of length `L`. -/
def liftConst (L : ℝ) : ℝ := 4 * π * |annulusOpBound 1 L| + 1

theorem liftConst_nonneg (L : ℝ) : 0 ≤ liftConst L := by unfold liftConst; positivity

theorem norm_aux_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

/-- **Approximation by smooth finite syntheses up to the trace**: `p` is within
`2 D_L ‖γD p‖ + η` of a smooth finite synthesis with profiles vanishing off `(δ, L − δ)`. -/
theorem exists_smooth_finSynth_near_trace (hL : 0 < L) (p : cylSub τ L) {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (δ : ℝ), 0 < δ ∧ (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      (∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0) ∧
      ∃ y : cylSub τ L, (y : CylTriple) = finSynth τ s ψ (fun n => deriv (ψ n)) ∧
        ‖ΦVa τ L p - ΦVa τ L y‖ ≤ 2 * liftConst L * ‖γD τ L p‖ + η := by
  classical
  set D := liftConst L with hD
  have hD0 : 0 ≤ D := liftConst_nonneg L
  set η' := η / (2 * D + 3) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨s, hs1, hs2⟩ := (((tendsto_norm_ΦVa_sub_cylTrunc hL.le p).eventually
    (gt_mem_nhds hη'0)).and ((tendsto_twoTrunc (γD τ L p)).eventually
      (Metric.ball_mem_nhds _ hη'0))).exists
  rw [dist_eq_norm] at hs2
  obtain ⟨ℓ, hℓγ, hℓ⟩ := exists_lift_twoTrunc (τ := τ) hL s (γD τ L p)
  have hψ : ‖twoTrunc s (γD τ L p)‖ ≤ ‖γD τ L p‖ + η' := by
    have := norm_le_insert' (twoTrunc s (γD τ L p)) (γD τ L p)
    linarith
  have hℓ' : ‖ΦVa τ L ℓ‖ ≤ D * (‖γD τ L p‖ + η') :=
    hℓ.trans (mul_le_mul_of_nonneg_left hψ hD0)
  have hℓT : ‖ΦVa τ L (ℓ - cylTrunc s ℓ)‖ ≤ ‖ΦVa τ L ℓ‖ :=
    norm_ΦVa_sub_cylTrunc_le hL.le s ℓ (by rw [hℓγ, twoTrunc_idem])
  set x := cylTrunc s p - cylTrunc s ℓ with hx
  have hγx : γVa τ L (ΦVa τ L x) = 0 := by
    rw [γVa_ΦVa, hx, map_sub, γD_cylTrunc, γD_cylTrunc, hℓγ, twoTrunc_idem, sub_self]
  obtain ⟨s', ψ, δ, hδ, hψs, hψ0, y, hy, hxy⟩ :=
    exists_smooth_finSynth_near hL (ΦVa τ L x) hγx hη'0
  refine ⟨s', ψ, δ, hδ, hψs, hψ0, y, hy, ?_⟩
  have e : ΦVa τ L p - ΦVa τ L y = ΦVa τ L (p - cylTrunc s p) + ΦVa τ L ℓ -
      ΦVa τ L (ℓ - cylTrunc s ℓ) + (ΦVa τ L x - ΦVa τ L y) := by
    rw [hx]; simp only [map_sub]; abel
  rw [e]
  have h3 : η' * (2 * D + 3) = η := by rw [hη']; field_simp
  calc _ ≤ ‖ΦVa τ L (p - cylTrunc s p)‖ + ‖ΦVa τ L ℓ‖ + ‖ΦVa τ L (ℓ - cylTrunc s ℓ)‖ +
        ‖ΦVa τ L x - ΦVa τ L y‖ := norm_aux_le _ _ _ _
    _ ≤ η' + D * (‖γD τ L p‖ + η') + D * (‖γD τ L p‖ + η') + η' := by
        have := hℓT.trans hℓ'
        linarith
    _ ≤ 2 * D * ‖γD τ L p‖ + η := by nlinarith

end ArithCoh.Jorgenson.Gluing.CollarDtN
