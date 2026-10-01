module

public import RequestProject.Lattice.Summable

/-!
# Soft localization (D.08)

For a full lattice `Λ ⊂ V`, a real subspace `L ⊂ V` (not necessarily rational) and parameters
`t, ε > 0`, the soft theta sum is
`Z_L(t, ε) = ∑_{v ∈ Λ} exp(-π t ‖v‖² - π ε⁻¹ dist(v, L)²)`,
and the soft relative dimension of `K ⊂ A` is `D_Λ(A/K; t, ε) = log Z_A - log Z_K`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real Filter Topology

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The soft theta sum `Z_L(t, ε)`. -/
def softZ (Λ : Submodule ℤ V) (L : Submodule ℝ V) (t ε : ℝ) : ℝ :=
  ∑' v : Λ, Real.exp (-π * t * ‖(v : V)‖ ^ 2 - π * ε⁻¹ * Metric.infDist (v : V) L ^ 2)

/-- The soft relative dimension `D_Λ(A/K; t, ε) = log Z_A(t, ε) - log Z_K(t, ε)`. -/
def softDim (Λ : Submodule ℤ V) (A K : Submodule ℝ V) (t ε : ℝ) : ℝ :=
  Real.log (softZ Λ A t ε) - Real.log (softZ Λ K t ε)

variable [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma softZ_term_le {t ε : ℝ} (hε : 0 ≤ ε) (L : Submodule ℝ V) (v : V) :
    Real.exp (-π * t * ‖v‖ ^ 2 - π * ε⁻¹ * Metric.infDist v L ^ 2) ≤
      Real.exp (-π * t * ‖v‖ ^ 2) := by
  apply Real.exp_le_exp.2
  have : 0 ≤ π * ε⁻¹ * Metric.infDist v L ^ 2 := by
    have := inv_nonneg.2 hε; positivity
  linarith

lemma summable_softZ {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (L : Submodule ℝ V) :
    Summable fun v : Λ =>
      Real.exp (-π * t * ‖(v : V)‖ ^ 2 - π * ε⁻¹ * Metric.infDist (v : V) L ^ 2) :=
  (summable_gaussian Λ ht).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun v => softZ_term_le hε L v)

lemma softZ_le_theta {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (L : Submodule ℝ V) :
    softZ Λ L t ε ≤ theta Λ t :=
  (summable_softZ Λ ht hε L).tsum_le_tsum (fun v => softZ_term_le hε L v) (summable_gaussian Λ ht)

lemma one_le_softZ {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (L : Submodule ℝ V) :
    1 ≤ softZ Λ L t ε := by
  have h := (summable_softZ Λ ht hε L).le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
  have h0 : Real.exp (-π * t * ‖((0 : Λ) : V)‖ ^ 2 -
      π * ε⁻¹ * Metric.infDist ((0 : Λ) : V) L ^ 2) = 1 := by
    simp [Metric.infDist_zero_of_mem (L.zero_mem)]
  rw [h0] at h
  exact h

lemma softZ_mono {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) {K A : Submodule ℝ V} (hKA : K ≤ A) :
    softZ Λ K t ε ≤ softZ Λ A t ε := by
  refine (summable_softZ Λ ht hε K).tsum_le_tsum (fun v => ?_) (summable_softZ Λ ht hε A)
  apply Real.exp_le_exp.2
  have h := Metric.infDist_le_infDist_of_subset (x := (v : V)) (show (K : Set V) ⊆ A from hKA)
    ⟨0, K.zero_mem⟩
  have h2 : Metric.infDist (v : V) A ^ 2 ≤ Metric.infDist (v : V) K ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg h 2
  have := inv_nonneg.2 hε
  have : 0 ≤ π * ε⁻¹ := by positivity
  nlinarith

open Classical in
/-- The hard-limit value `∑_{v ∈ Λ ∩ L} e^{-π t ‖v‖²}`. -/
def hardZ (L : Submodule ℝ V) (t : ℝ) : ℝ :=
  ∑' v : Λ, if (v : V) ∈ L then Real.exp (-π * t * ‖(v : V)‖ ^ 2) else 0

lemma tendsto_softZ {t : ℝ} (ht : 0 < t) (L : Submodule ℝ V) :
    Tendsto (fun ε => softZ Λ L t ε) (𝓝[>] 0) (𝓝 (hardZ Λ L t)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_gaussian Λ ht) (fun v => ?_) ?_
  · by_cases hv : (v : V) ∈ L
    · simp only [hv, if_true, Metric.infDist_zero_of_mem (s := (L : Set V)) hv]
      simp
    · simp only [hv, if_false]
      have hpos : 0 < Metric.infDist (v : V) L :=
        (IsClosed.notMem_iff_infDist_pos L.closed_of_finiteDimensional ⟨0, L.zero_mem⟩).1 hv
      apply Real.tendsto_exp_atBot.comp
      apply tendsto_atBot_add_const_left
      have hc : 0 < π * Metric.infDist (v : V) L ^ 2 := by positivity
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hc
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
  · filter_upwards [self_mem_nhdsWithin] with ε hε v
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact softZ_term_le (le_of_lt hε) L v

/-- **D.08 (soft monotonicity, flags, and the hard limit).** For `K ⊂ A` and `t, ε > 0`,
`0 ≤ D_Λ(A/K; t, ε) ≤ log Θ_Λ(t)`; soft dimensions telescope along flags `K ⊂ A ⊂ B`;
`Z_L(t, ε) → ∑_{v ∈ Λ ∩ L} e^{-πt‖v‖²}` as `ε ↓ 0`; and the hard-limit relative dimension is
zero whenever `Λ ∩ A = Λ ∩ K`, regardless of `dim(A/K)`. -/
theorem soft_order {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) {K A B : Submodule ℝ V}
    (hKA : K ≤ A) :
    (0 ≤ softDim Λ A K t ε ∧ softDim Λ A K t ε ≤ Real.log (theta Λ t)) ∧
    softDim Λ B K t ε = softDim Λ B A t ε + softDim Λ A K t ε ∧
    (∀ L : Submodule ℝ V, Tendsto (fun ε => softZ Λ L t ε) (𝓝[>] 0) (𝓝 (hardZ Λ L t))) ∧
    ((∀ v ∈ Λ, v ∈ A → v ∈ K) →
      Tendsto (fun ε => softDim Λ A K t ε) (𝓝[>] 0) (𝓝 0)) := by
  refine ⟨⟨?_, ?_⟩, by unfold softDim; ring, fun L => tendsto_softZ Λ ht L, fun hAK => ?_⟩
  · rw [softDim, sub_nonneg]
    exact Real.log_le_log (by linarith [one_le_softZ Λ ht hε.le K]) (softZ_mono Λ ht hε.le hKA)
  · have h1 := Real.log_nonneg (one_le_softZ Λ ht hε.le K)
    have h2 := Real.log_le_log (by linarith [one_le_softZ Λ ht hε.le A])
      (softZ_le_theta Λ ht hε.le A)
    rw [softDim]; linarith
  · have heq : hardZ Λ A t = hardZ Λ K t := by
      refine tsum_congr fun v => ?_
      by_cases hv : (v : V) ∈ A
      · simp [hv, hAK v v.2 hv]
      · have : (v : V) ∉ K := fun h => hv (hKA h)
        simp [hv, this]
    have hpos : 0 < hardZ Λ K t := by
      have := tendsto_softZ Λ ht K
      exact lt_of_lt_of_le one_pos (ge_of_tendsto this (by
        filter_upwards [self_mem_nhdsWithin] with ε hε using one_le_softZ Λ ht (le_of_lt hε) K))
    have hA := ((tendsto_softZ Λ ht A).log (by rw [heq]; exact hpos.ne'))
    have hK := ((tendsto_softZ Λ ht K).log hpos.ne')
    have := hA.sub hK
    rw [heq, sub_self] at this
    exact this

end ArithCoh
