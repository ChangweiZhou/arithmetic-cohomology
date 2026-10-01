module

public import RequestProject.Lattice.Summable

/-!
# A quantitative Gaussian packing bound (V.03)
-/

@[expose] public section

noncomputable section

open Module Submodule Real MeasureTheory Metric

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Volume packing: if distinct points of a finite set `S` are at distance at least `ℓ > 0` from
each other and all lie in the open ball of radius `ρ ≥ 0`, then `#S (ℓ/2)^R ≤ (ρ + ℓ/2)^R`. -/
lemma card_mul_pow_le_of_separated [Nontrivial V] {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : 0 ≤ ρ)
    (S : Finset V) (hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ℓ ≤ ‖v - w‖) (hS : ∀ v ∈ S, ‖v‖ < ρ) :
    (S.card : ℝ) * (ℓ / 2) ^ finrank ℝ V ≤ (ρ + ℓ / 2) ^ finrank ℝ V := by
  set μ : Measure V := Measure.addHaar
  have hr : 0 ≤ ℓ / 2 := by positivity
  have hB0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hBt : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (S : Set V).PairwiseDisjoint (fun v => ball v (ℓ / 2)) := by
    intro v hv w hw hvw
    refine Set.disjoint_left.2 fun x hxv hxw => ?_
    have h1 := hsep v hv w hw hvw
    rw [mem_ball, dist_eq_norm] at hxv hxw
    have : ‖v - w‖ < ℓ := by
      calc ‖v - w‖ = ‖(x - w) - (x - v)‖ := by congr 1; abel
        _ ≤ ‖x - w‖ + ‖x - v‖ := norm_sub_le _ _
        _ < ℓ / 2 + ℓ / 2 := add_lt_add hxw hxv
        _ = ℓ := by ring
    linarith
  have hsub : (⋃ v ∈ S, ball v (ℓ / 2)) ⊆ ball (0 : V) (ρ + ℓ / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨v, hv, hx⟩ := hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball, dist_zero_right]
    calc ‖x‖ = ‖(x - v) + v‖ := by congr 1; abel
      _ ≤ ‖x - v‖ + ‖v‖ := norm_add_le _ _
      _ < ℓ / 2 + ρ := add_lt_add hx (hS v hv)
      _ = ρ + ℓ / 2 := by ring
  have hmeas := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun v _ => measurableSet_ball)] at hmeas
  rw [Finset.sum_congr rfl (fun v _ => Measure.addHaar_ball μ v hr), Finset.sum_const,
    Measure.addHaar_ball μ (0 : V) (show 0 ≤ ρ + ℓ / 2 by positivity), nsmul_eq_mul,
    ← mul_assoc] at hmeas
  have h2 := (ENNReal.mul_le_mul_iff_left hB0 hBt).1 hmeas
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  exact h2

variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Lattice points in a ball: `#{v ∈ Λ : ‖v‖ < (j + 1) ℓ} ≤ (2j + 3)^R`. -/
lemma card_lattice_ball_le [Nontrivial V] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hmin : ∀ v ∈ Λ, v ≠ 0 → ℓ ≤ ‖v‖) (j : ℕ) (F : Finset Λ)
    (hF : ∀ v ∈ F, ‖(v : V)‖ < (j + 1) * ℓ) :
    (F.card : ℝ) ≤ (2 * j + 3) ^ finrank ℝ V := by
  classical
  set S : Finset V := F.map (Function.Embedding.subtype _)
  have hcard : S.card = F.card := Finset.card_map _
  have hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ℓ ≤ ‖v - w‖ := by
    intro v hv w hw hvw
    simp only [S, Finset.mem_map, Function.Embedding.coe_subtype] at hv hw
    obtain ⟨v', -, rfl⟩ := hv
    obtain ⟨w', -, rfl⟩ := hw
    exact hmin _ (Λ.sub_mem v'.2 w'.2) (sub_ne_zero.2 hvw)
  have hS : ∀ v ∈ S, ‖v‖ < (j + 1) * ℓ := by
    intro v hv
    simp only [S, Finset.mem_map, Function.Embedding.coe_subtype] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    exact hF v' hv'
  have h := card_mul_pow_le_of_separated hℓ (by positivity) S hsep hS
  rw [hcard] at h
  have heq : ((j + 1 : ℝ) * ℓ + ℓ / 2) = (2 * j + 3) * (ℓ / 2) := by ring
  rw [heq, mul_pow] at h
  have hpos : 0 < (ℓ / 2) ^ finrank ℝ V := by positivity
  exact le_of_mul_le_mul_right h hpos

lemma summable_packing_series' {c : ℝ} (hc : 0 < c) (R : ℕ) :
    Summable fun j : ℕ => ((2 * (j + 1) + 3 : ℝ)) ^ R * Real.exp (-π * (j + 1) ^ 2 * c) := by
  have hr : 0 < π * c := by positivity
  have hs := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul R hr)
  refine (hs.mul_left (5 ^ R)).of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
  push_cast
  have h1 : (2 * ((j : ℝ) + 1) + 3) ^ R ≤ (5 * ((j : ℝ) + 1)) ^ R :=
    pow_le_pow_left₀ (by positivity) (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]) R
  have h2 : Real.exp (-π * ((j : ℝ) + 1) ^ 2 * c) ≤ Real.exp (-(π * c) * ((j : ℝ) + 1)) := by
    apply Real.exp_le_exp.2
    have : ((j : ℝ) + 1) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    nlinarith
  calc (2 * ((j : ℝ) + 1) + 3) ^ R * Real.exp (-π * ((j : ℝ) + 1) ^ 2 * c)
      ≤ (5 * ((j : ℝ) + 1)) ^ R * Real.exp (-(π * c) * ((j : ℝ) + 1)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 5 ^ R * (((j : ℝ) + 1) ^ R * Real.exp (-(π * c) * ((j : ℝ) + 1))) := by
        rw [mul_pow]; ring

lemma summable_packing_series {ℓ : ℝ} (hℓ : 0 < ℓ) (R : ℕ) :
    Summable fun j : ℕ => ((2 * (j + 1) + 3 : ℝ)) ^ R * Real.exp (-π * (j + 1) ^ 2 * ℓ ^ 2) :=
  summable_packing_series' (by positivity) R

/-- The packing bound at temperature `τ > 0`:
`Θ_Λ(τ) - 1 ≤ ∑_{j ≥ 1} (2j + 3)^R e^{-π τ j² ℓ²}`. -/
theorem theta_tail_le_temp [Nontrivial V] {ℓ τ : ℝ} (hℓ : 0 < ℓ) (hτ : 0 < τ)
    (hmin : ∀ v ∈ Λ, v ≠ 0 → ℓ ≤ ‖v‖) :
    theta Λ τ - 1 ≤
      ∑' j : ℕ, ((2 * (j + 1) + 3 : ℝ)) ^ finrank ℝ V *
        Real.exp (-π * (j + 1) ^ 2 * (τ * ℓ ^ 2)) := by
  classical
  set R := finrank ℝ V
  set a : ℕ → ℝ := fun j => ((2 * (j + 1) + 3 : ℝ)) ^ R *
    Real.exp (-π * (j + 1) ^ 2 * (τ * ℓ ^ 2)) with ha
  have hasum := summable_packing_series' (show 0 < τ * ℓ ^ 2 by positivity) R
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  set f : Λ → ℝ := fun v => Real.exp (-π * τ * ‖(v : V)‖ ^ 2) with hf
  have hfs : Summable f := summable_gaussian Λ hτ
  set g : Λ → ℝ := fun v => if v = 0 then 0 else f v with hg
  have hgs : Summable g := hfs.of_nonneg_of_le
    (fun v => by simp only [hg, hf]; split_ifs <;> positivity)
    (fun v => by simp only [hg, hf]; split_ifs <;> simp [(Real.exp_pos _).le])
  have htheta : theta Λ τ = 1 + ∑' v, g v := by
    rw [theta, hfs.tsum_eq_add_tsum_ite 0]
    simp [hf, hg]
  rw [htheta, add_sub_cancel_left]
  refine hgs.tsum_le_of_sum_le fun s => ?_
  -- the shell index of a nonzero vector
  set k : Λ → ℕ := fun v => ⌊‖(v : V)‖ / ℓ⌋₊ - 1 with hk
  have hkprop : ∀ v : Λ, v ≠ 0 →
      ((k v : ℝ) + 1) * ℓ ≤ ‖(v : V)‖ ∧ ‖(v : V)‖ < ((k v : ℝ) + 2) * ℓ := by
    intro v hv
    have hv' : ℓ ≤ ‖(v : V)‖ := hmin v v.2 (fun h => hv (Subtype.ext h))
    have hx : 1 ≤ ‖(v : V)‖ / ℓ := by rw [le_div_iff₀ hℓ]; linarith
    have hn1 : 1 ≤ ⌊‖(v : V)‖ / ℓ⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hcast : ((k v : ℕ) : ℝ) + 1 = (⌊‖(v : V)‖ / ℓ⌋₊ : ℝ) := by
      rw [hk]; simp only
      rw [Nat.cast_sub hn1]; ring
    have hfl := Nat.floor_le (show 0 ≤ ‖(v : V)‖ / ℓ by positivity)
    have hlt := Nat.lt_floor_add_one (‖(v : V)‖ / ℓ)
    constructor
    · rw [hcast, ← le_div_iff₀ hℓ]; exact hfl
    · rw [show (k v : ℝ) + 2 = ((k v : ℝ) + 1) + 1 by ring, hcast, ← div_lt_iff₀ hℓ]; exact hlt
  set s' := s.filter (fun v => v ≠ 0)
  have hsum1 : ∑ v ∈ s, g v = ∑ v ∈ s', f v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hg]; simp only; split_ifs <;> simp_all
  rw [hsum1]
  have hstep : ∀ v ∈ s', f v ≤ Real.exp (-π * ((k v : ℝ) + 1) ^ 2 * (τ * ℓ ^ 2)) := by
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_filter.1 hv).2
    have h := (hkprop v hv0).1
    apply Real.exp_le_exp.2
    have h0 : 0 ≤ ((k v : ℝ) + 1) * ℓ := by positivity
    have : (((k v : ℝ) + 1) * ℓ) ^ 2 ≤ ‖(v : V)‖ ^ 2 := pow_le_pow_left₀ h0 h 2
    have hpt : 0 ≤ π * τ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hpt]
  calc ∑ v ∈ s', f v
      ≤ ∑ v ∈ s', Real.exp (-π * ((k v : ℝ) + 1) ^ 2 * (τ * ℓ ^ 2)) := Finset.sum_le_sum hstep
    _ = ∑ j ∈ s'.image k, ∑ v ∈ s' with k v = j,
          Real.exp (-π * ((k v : ℝ) + 1) ^ 2 * (τ * ℓ ^ 2)) :=
        (Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem k hv) _).symm
    _ = ∑ j ∈ s'.image k, ((s'.filter (fun v => k v = j)).card : ℝ) *
          Real.exp (-π * ((j : ℝ) + 1) ^ 2 * (τ * ℓ ^ 2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s'.image k, a j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [ha]
        simp only
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have := card_lattice_ball_le Λ hℓ hmin (j + 1) (s'.filter (fun v => k v = j)) (by
          intro v hv
          obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
          have hv0 : v ≠ 0 := (Finset.mem_filter.1 hv1).2
          have := (hkprop v hv0).2
          rw [hv2] at this
          push_cast
          linarith)
        push_cast at this
        calc _ ≤ (2 * ((j : ℝ) + 1) + 3) ^ R := this
          _ = _ := by ring_nf
    _ ≤ ∑' j, a j := hasum.sum_le_tsum _ (fun j _ => ha0 j)

/-- **V.03 (theta tail from the first minimum), general form.** If `ℓ > 0` bounds the norms of
all nonzero lattice vectors from below, then
`Θ_Λ(1) - 1 ≤ ∑_{j ≥ 1} (2j + 3)^R e^{-π j² ℓ²}`. -/
theorem theta_tail_le [Nontrivial V] {ℓ : ℝ} (hℓ : 0 < ℓ) (hmin : ∀ v ∈ Λ, v ≠ 0 → ℓ ≤ ‖v‖) :
    theta Λ 1 - 1 ≤
      ∑' j : ℕ, ((2 * (j + 1) + 3 : ℝ)) ^ finrank ℝ V * Real.exp (-π * (j + 1) ^ 2 * ℓ ^ 2) := by
  simpa using theta_tail_le_temp Λ hℓ one_pos hmin

end ArithCoh
