module

public import RequestProject.Lattice.Poisson
public import RequestProject.Lattice.PackingAsymp

/-!
# Counting lattice points from an exponentially small spanning set (V.05)

If a full lattice `Λ` of rank `R` contains `R` independent vectors of norm `≤ b`, its covering
radius is at most `ρ = R b / 2`, and for every `r`,
`vol B(r - ρ) ≤ #(Λ ∩ B(r)) covol Λ ≤ vol B(r + ρ)`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real MeasureTheory Metric Filter Topology

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma finite_norm_le (r : ℝ) : Set.Finite {v : Λ | ‖(v : V)‖ ≤ r} :=
  (finite_norm_lt Λ (r + 1)).subset fun v (hv : ‖(v : V)‖ ≤ r) => show ‖(v : V)‖ < r + 1 by linarith

/-- The number `#(Λ ∩ B(r))` of lattice vectors of norm at most `r`. -/
def latticeCount (r : ℝ) : ℕ := (finite_norm_le Λ r).toFinset.card

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- Rounding coordinates: if `Λ` contains `R = dim V` independent vectors of norm `≤ b`, every point
lies within `R b / 2` of `Λ`. -/
lemma exists_mem_near_of_independent {ι : Type*} [Fintype ι] (v : ι → V)
    (hcard : Fintype.card ι = finrank ℝ V) (hli : LinearIndependent ℝ v) (hvΛ : ∀ i, v i ∈ Λ)
    {b : ℝ} (hvb : ∀ i, ‖v i‖ ≤ b) (x : V) :
    ∃ g ∈ Λ, ‖x - g‖ ≤ Fintype.card ι * b / 2 := by
  classical
  by_cases hι : Nonempty ι
  · let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
    set c := B.repr x with hc
    refine ⟨∑ i, (round (c i) : ℤ) • v i,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvΛ i), ?_⟩
    have hx : x = ∑ i, c i • v i := by
      conv_lhs => rw [← B.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    have hdiff : x - ∑ i, (round (c i) : ℤ) • v i = ∑ i, (c i - round (c i)) • v i := by
      conv_lhs => rw [hx]
      simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
    rw [hdiff]
    calc ‖∑ i, (c i - round (c i)) • v i‖ ≤ ∑ i, ‖(c i - round (c i)) • v i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, b / 2 := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs]
          have h1 := abs_sub_round (c i)
          have h2 := hvb i
          have h3 := norm_nonneg (v i)
          nlinarith [abs_nonneg (c i - round (c i))]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · have h0 : finrank ℝ V = 0 := by
      rw [← hcard]; exact Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hι)
    haveI : Subsingleton V := Module.finrank_zero_iff.1 h0
    have hcard0 : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hι)
    exact ⟨0, zero_mem _, by simp [Subsingleton.elim x 0, hcard0]⟩

variable [MeasurableSpace V] [BorelSpace V]

/-- The volume of any measurable set `A` is `∫_F #{g ∈ Λ : x - g ∈ A} dx` over the fundamental
domain `F`. -/
lemma volume_eq_lintegral_count {A : Set V} (hA : MeasurableSet A) :
    volume A = ∫⁻ x in ZSpan.fundamentalDomain (latticeBasis Λ),
      ∑' g : Λ, A.indicator (1 : V → ENNReal) (x - g) := by
  have hF := isAddFundamentalDomain_latticeBasis Λ volume
  haveI : VAddInvariantMeasure Λ V volume :=
    ⟨fun c s _ => by simp [Submodule.vadd_def]⟩
  rw [← lintegral_indicator_one hA, hF.lintegral_eq_tsum', lintegral_tsum]
  · refine tsum_congr fun g => ?_
    congr 1
    ext x
    congr 1
    rw [Submodule.vadd_def, vadd_eq_add, NegMemClass.coe_neg, neg_add_eq_sub]
  · intro g
    refine ((measurable_one.indicator hA).comp (measurable_const_add (-(g : V)))).aemeasurable.congr
      (Eventually.of_forall fun x => ?_)
    simp only [Function.comp, neg_add_eq_sub]

lemma volume_fundamentalDomain :
    volume (ZSpan.fundamentalDomain (latticeBasis Λ)) = ENNReal.ofReal (ZLattice.covolume Λ) := by
  have hF := isAddFundamentalDomain_latticeBasis Λ volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hF, Measure.real,
    ENNReal.ofReal_toReal]
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne

/-- **V.05 (sandwich).** If every point lies within `ρ` of `Λ`, then
`vol B(r - ρ) ≤ #(Λ ∩ B(r)) covol Λ ≤ vol B(r + ρ)`. -/
theorem count_sandwich {ρ : ℝ} (r : ℝ) (hcov : ∀ x : V, ∃ g ∈ Λ, ‖x - g‖ ≤ ρ) :
    volume (closedBall (0 : V) (r - ρ)) ≤
        latticeCount Λ r * ENNReal.ofReal (ZLattice.covolume Λ) ∧
      (latticeCount Λ r : ENNReal) * ENNReal.ofReal (ZLattice.covolume Λ) ≤
        volume (closedBall (0 : V) (r + ρ)) := by
  classical
  set S := (finite_norm_le Λ r).toFinset with hS
  have hmemS : ∀ v : Λ, v ∈ S ↔ ‖(v : V)‖ ≤ r := fun v => by simp [hS]
  set F := ZSpan.fundamentalDomain (latticeBasis Λ)
  have hvolF := volume_fundamentalDomain Λ
  constructor
  · rw [volume_eq_lintegral_count Λ measurableSet_closedBall, ← hvolF, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun x _ => ?_
    obtain ⟨h, hh, hxh⟩ := hcov x
    set h' : Λ := ⟨h, hh⟩
    let T := S.image fun v => h' - v
    have hsupp : ∀ g ∉ T, (closedBall (0 : V) (r - ρ)).indicator (1 : V → ENNReal) (x - g) = 0 := by
      intro g hg
      rw [Set.indicator_of_notMem]
      intro hmem
      apply hg
      rw [Finset.mem_image]
      refine ⟨h' - g, (hmemS _).2 ?_, by abel⟩
      rw [mem_closedBall, dist_zero_right] at hmem
      have : ((h' - g : Λ) : V) = (h - x) + (x - g) := by simp [h']
      rw [this]
      calc ‖(h - x) + (x - (g : V))‖ ≤ ‖h - x‖ + ‖x - g‖ := norm_add_le _ _
        _ ≤ ρ + (r - ρ) := by rw [norm_sub_rev] at hxh; linarith
        _ = r := by ring
    rw [tsum_eq_sum hsupp]
    calc ∑ g ∈ T, (closedBall (0 : V) (r - ρ)).indicator (1 : V → ENNReal) (x - g)
        ≤ ∑ _g ∈ T, (1 : ENNReal) := Finset.sum_le_sum fun g _ => by
          by_cases hg : x - (g : V) ∈ closedBall (0 : V) (r - ρ)
          · simp [Set.indicator_of_mem hg]
          · simp [Set.indicator_of_notMem hg]
      _ = T.card := by simp
      _ ≤ S.card := by exact_mod_cast Finset.card_image_le
      _ = latticeCount Λ r := rfl
  · rw [volume_eq_lintegral_count Λ measurableSet_closedBall, ← hvolF, ← setLIntegral_const]
    refine setLIntegral_mono (Measurable.ennreal_tsum fun g =>
      (measurable_one.indicator measurableSet_closedBall).comp (measurable_id.sub_const _))
      fun x _ => ?_
    obtain ⟨h, hh, hxh⟩ := hcov x
    set h' : Λ := ⟨h, hh⟩
    have hinj : Set.InjOn (fun v : Λ => h' - v) S := fun a _ b _ hab => by simpa using hab
    calc (latticeCount Λ r : ENNReal) = ∑ _v ∈ S, (1 : ENNReal) := by simp [latticeCount, hS]
      _ = ∑ v ∈ S, (closedBall (0 : V) (r + ρ)).indicator (1 : V → ENNReal) (x - ((h' - v : Λ) : V)) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [Set.indicator_of_mem]
          · rfl
          rw [mem_closedBall, dist_zero_right]
          have : x - ((h' - v : Λ) : V) = (x - h) + v := by simp [h']; abel
          rw [this]
          calc ‖(x - h) + (v : V)‖ ≤ ‖x - h‖ + ‖(v : V)‖ := norm_add_le _ _
            _ ≤ ρ + r := add_le_add hxh ((hmemS v).1 hv)
            _ = r + ρ := by ring
      _ = ∑ g ∈ S.image (fun v => h' - v), (closedBall (0 : V) (r + ρ)).indicator (1 : V → ENNReal) (x - g) :=
          (Finset.sum_image (f := fun g : Λ =>
            (closedBall (0 : V) (r + ρ)).indicator (1 : V → ENNReal) (x - g)) hinj).symm
      _ ≤ ∑' g : Λ, (closedBall (0 : V) (r + ρ)).indicator (1 : V → ENNReal) (x - g) := ENNReal.sum_le_tsum _

/-- Quantitative form of the sandwich: if `0 ≤ ρ ≤ r/2`, then
`|log #(Λ ∩ B(r)) + log covol Λ - log vol B(r)| ≤ 2 R ρ / r`. -/
theorem abs_log_count_sub_le {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) (hρr : ρ ≤ r / 2)
    (hcov : ∀ x : V, ∃ g ∈ Λ, ‖x - g‖ ≤ ρ) :
    |Real.log (latticeCount Λ r) + Real.log (ZLattice.covolume Λ) -
        Real.log (volume (closedBall (0 : V) r)).toReal| ≤ 2 * finrank ℝ V * (ρ / r) := by
  set R := finrank ℝ V
  set u := (volume (ball (0 : V) 1)).toReal with hu
  have hu0 : 0 < u := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hvol : ∀ s : ℝ, 0 ≤ s → (volume (closedBall (0 : V) s)).toReal = s ^ R * u := by
    intro s hs
    rw [Measure.addHaar_closedBall volume 0 hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (pow_nonneg hs _)]
  obtain ⟨h1, h2⟩ := count_sandwich Λ r hcov
  set N := (latticeCount Λ r : ℝ)
  set cv := ZLattice.covolume Λ
  have hcv : 0 < cv := covolume_pos' Λ
  have h1' : (r - ρ) ^ R * u ≤ N * cv := by
    rw [← hvol _ (by linarith)]
    have := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hcv.le] at this
  have h2' : N * cv ≤ (r + ρ) ^ R * u := by
    rw [← hvol _ (by linarith)]
    have := ENNReal.toReal_mono measure_closedBall_lt_top.ne h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hcv.le] at this
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ρ / r := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := hε ▸ div_nonneg hρ hr.le
  have hε1 : ε ≤ 1 / 2 := by rw [hε, div_le_iff₀ hr]; linarith
  have hρε : ρ = r * ε := by rw [hε]; field_simp
  rw [hρε, show r - r * ε = r * (1 - ε) by ring] at h1'
  rw [hρε, show r + r * ε = r * (1 + ε) by ring] at h2'
  rw [← hε]
  have h1ε : 0 < 1 - ε := by linarith
  have hrR : 0 < r ^ R * u := by positivity
  have hpos : 0 < N * cv := lt_of_lt_of_le (by positivity) h1'
  have hN : 0 < N := pos_of_mul_pos_left hpos hcv.le
  have hE : Real.log N + Real.log cv - Real.log (volume (closedBall (0 : V) r)).toReal =
      Real.log (N * cv / (r ^ R * u)) := by
    rw [hvol r hr.le, Real.log_div hpos.ne' hrR.ne', Real.log_mul hN.ne' hcv.ne']
  rw [hE, abs_le]
  have hlo : (1 - ε) ^ R ≤ N * cv / (r ^ R * u) := by
    rw [le_div_iff₀ hrR]
    calc (1 - ε) ^ R * (r ^ R * u) = (r * (1 - ε)) ^ R * u := by rw [mul_pow]; ring
      _ ≤ N * cv := h1'
  have hhi : N * cv / (r ^ R * u) ≤ (1 + ε) ^ R := by
    rw [div_le_iff₀ hrR]
    calc N * cv ≤ (r * (1 + ε)) ^ R * u := h2'
      _ = (1 + ε) ^ R * (r ^ R * u) := by rw [mul_pow]; ring
  have hlog1 : Real.log (1 + ε) ≤ ε := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by linarith); linarith
  have hlog2 : -(2 * ε) ≤ Real.log (1 - ε) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - ε by linarith)
    have : -(2 * ε) ≤ 1 - (1 - ε)⁻¹ := by
      rw [show 1 - (1 - ε)⁻¹ = -(ε / (1 - ε)) by field_simp; ring, neg_le_neg_iff,
        div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hRnn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  constructor
  · have := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow] at this
    nlinarith
  · have := Real.log_le_log (by positivity) hhi
    rw [Real.log_pow] at this
    nlinarith

/-- `K (n+1)^k e^{-δ n} → 0` for `δ > 0`. -/
lemma tendsto_poly_mul_exp_neg (K : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => K * ((n : ℝ) + 1) ^ k * Real.exp (-(δ * n))) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop hδ :
      Tendsto (fun n : ℕ => δ * ((n : ℝ) + 1)) atTop atTop)).const_mul (K * Real.exp δ / δ ^ k)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp]
  have hδk : δ ^ k ≠ 0 := pow_ne_zero _ hδ.ne'
  rw [mul_pow, show -(δ * ((n : ℝ) + 1)) = -(δ * n) + -δ by ring, Real.exp_add, Real.exp_neg δ]
  field_simp

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **V.05 (counting from an exponentially small spanning set).** Let `Λ_n ⊂ ℝ^{R_n}` be full
lattices with `1 ≤ R_n ≤ A (n+1)`, each containing `R_n` independent vectors of norm
`≤ C e^{-δ n}` (`δ > 0`), and let the radii satisfy `r_n ≥ c (n+1)^{-p}` (`c > 0`), e.g. fixed
positive or polynomially shrinking radii. Then
`log #(Λ_n ∩ B(r_n)) = -log covol Λ_n + log vol B_{R_n}(r_n) + o(1)`. -/
theorem log_count_asymp (R : ℕ → ℕ) (hR1 : ∀ n, 1 ≤ R n) (A : ℝ)
    (hRlin : ∀ n, (R n : ℝ) ≤ A * ((n : ℝ) + 1))
    (Λ : ∀ n, Submodule ℤ (𝔼 (R n))) [∀ n, DiscreteTopology (Λ n)] [∀ n, IsZLattice ℝ (Λ n)]
    (v : ∀ n, Fin (R n) → 𝔼 (R n)) (hli : ∀ n, LinearIndependent ℝ (v n))
    (hvΛ : ∀ n i, v n i ∈ Λ n) {C δ : ℝ} (hδ : 0 < δ)
    (hvb : ∀ n i, ‖v n i‖ ≤ C * Real.exp (-(δ * n)))
    (r : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (p : ℕ) (hr : ∀ n : ℕ, c / ((n : ℝ) + 1) ^ p ≤ r n) :
    Tendsto (fun n => Real.log (latticeCount (Λ n) (r n)) + Real.log (ZLattice.covolume (Λ n)) -
      Real.log (volume (closedBall (0 : 𝔼 (R n)) (r n))).toReal) atTop (𝓝 0) := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hvb 0 ⟨0, hR1 0⟩)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hA : 0 ≤ A := by
    have h := (show (0 : ℝ) ≤ R 0 from Nat.cast_nonneg _).trans (hRlin 0)
    simp only [CharP.cast_eq_zero, zero_add, mul_one] at h
    exact h
  set K := A ^ 2 * C / c with hK
  have hlim := tendsto_poly_mul_exp_neg K (p + 2) hδ
  have hsmall := hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hsmall] with n hn
  set ρ := (R n : ℝ) * (C * Real.exp (-(δ * n))) / 2 with hρ
  have hcov : ∀ x : 𝔼 (R n), ∃ g ∈ Λ n, ‖x - g‖ ≤ ρ := by
    intro x
    have := exists_mem_near_of_independent (Λ n) (v n) (by simp) (hli n) (hvΛ n) (hvb n) x
    simpa [hρ] using this
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrpos : 0 < r n := lt_of_lt_of_le (by positivity) (hr n)
  have hRpos : (1 : ℝ) ≤ R n := by exact_mod_cast hR1 n
  have hρ0 : 0 ≤ ρ := by positivity
  -- the key bound `2 R ρ / r ≤ K (n+1)^{p+2} e^{-δ n}`
  have hkey : 2 * (R n : ℝ) * (ρ / r n) ≤ K * ((n : ℝ) + 1) ^ (p + 2) * Real.exp (-(δ * n)) := by
    have hinv : 1 / r n ≤ ((n : ℝ) + 1) ^ p / c := by
      rw [div_le_div_iff₀ hrpos hc, one_mul]
      have := hr n
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hR2 : (R n : ℝ) * R n ≤ A ^ 2 * ((n : ℝ) + 1) ^ 2 := by
      have := mul_le_mul (hRlin n) (hRlin n) (by positivity) (by positivity)
      nlinarith
    have hE := Real.exp_pos (-(δ * n))
    calc 2 * (R n : ℝ) * (ρ / r n) = (R n * R n) * (C * Real.exp (-(δ * n))) * (1 / r n) := by
          rw [hρ]; ring
      _ ≤ (A ^ 2 * ((n : ℝ) + 1) ^ 2) * (C * Real.exp (-(δ * n))) * (((n : ℝ) + 1) ^ p / c) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hR2 (by positivity)) hinv
            (by positivity) (by positivity)
      _ = K * ((n : ℝ) + 1) ^ (p + 2) * Real.exp (-(δ * n)) := by
          rw [hK, pow_add]; field_simp
  have hρr : ρ ≤ r n / 2 := by
    have h1 : 2 * (R n : ℝ) * (ρ / r n) ≤ 1 := hkey.trans hn
    have h2 : 2 * (ρ / r n) ≤ 1 := by
      have : 0 ≤ ρ / r n := div_nonneg hρ0 hrpos.le
      nlinarith
    have h3 : ρ / r n ≤ 1 / 2 := by linarith
    rw [div_le_iff₀ hrpos] at h3
    linarith
  rw [Real.norm_eq_abs]
  refine (abs_log_count_sub_le (Λ n) hρ0 hrpos hρr hcov).trans ?_
  rw [finrank_euclideanSpace_fin]
  exact hkey

end ArithCoh
