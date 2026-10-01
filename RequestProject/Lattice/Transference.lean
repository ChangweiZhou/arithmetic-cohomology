module

public import RequestProject.Lattice.Packing
public import RequestProject.Lattice.PackingAsymp
public import RequestProject.Lattice.Shifted
public import RequestProject.Lattice.Profile

/-!
# Coarse Euclidean transference (V.06)

`λ_R(Λ) λ₁(Λ^#) ≤ 2R` for a full lattice of rank `R ≥ 1`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real MeasureTheory Metric

namespace ArithCoh

lemma five_mul_exp_neg_pi_lt : 5 * Real.exp (-π) < 1 / 4 := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : (20 : ℝ) < Real.exp 3 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    nlinarith
  have hpi : Real.exp 3 < Real.exp π := Real.exp_lt_exp.2 Real.pi_gt_three
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp π := Real.exp_pos _
  rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- If all nonzero dual vectors have norm `≥ ℓ` and `s ≥ R/ℓ²`, then
`Θ_{Λ^#}(s) - 1 < 1/3`. -/
lemma dual_theta_tail_lt [Nontrivial V] {ℓ s : ℝ} (hℓ : 0 < ℓ)
    (hmin : ∀ w ∈ dualLattice Λ, w ≠ 0 → ℓ ≤ ‖w‖) (hs : (finrank ℝ V : ℝ) / ℓ ^ 2 ≤ s) :
    theta (dualLattice Λ) s - 1 < 1 / 3 := by
  set R := finrank ℝ V
  have hR : (1 : ℝ) ≤ R := by
    have : 0 < R := Module.finrank_pos
    exact_mod_cast this
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hsl : (R : ℝ) ≤ s * ℓ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hs
  set q := 5 * Real.exp (-π) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 := five_mul_exp_neg_pi_lt
  have htail := theta_tail_le_temp (dualLattice Λ) hℓ hs0 hmin
  have hgeo : Summable fun j : ℕ => q ^ (j + 1) :=
    (summable_geometric_of_lt_one hq0 (by linarith)).mul_left q |>.congr fun j => by ring
  have hterm : ∀ j : ℕ, ((2 * (j + 1) + 3 : ℝ)) ^ R * Real.exp (-π * (j + 1) ^ 2 * (s * ℓ ^ 2))
      ≤ q ^ (j + 1) := by
    intro j
    have h5 := two_mul_add_three_le_five_pow (j + 1) (by omega)
    push_cast at h5
    set n : ℕ := j + 1 with hn
    have hn' : ((j : ℝ) + 1) = (n : ℝ) := by rw [hn]; push_cast; ring
    rw [hn']
    rw [hn'] at h5
    calc ((2 * (n : ℝ) + 3)) ^ R * Real.exp (-π * (n : ℝ) ^ 2 * (s * ℓ ^ 2))
        ≤ ((5 : ℝ) ^ (n ^ 2)) ^ R * Real.exp (-π * (n : ℝ) ^ 2 * R) := by
          apply mul_le_mul (pow_le_pow_left₀ (by positivity) h5 R) _ (by positivity)
            (by positivity)
          apply Real.exp_le_exp.2
          have : 0 ≤ π * (n : ℝ) ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hsl this]
      _ = q ^ (n ^ 2 * R) := by
          rw [hq, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
          congr 2
          push_cast; ring
      _ ≤ q ^ n := by
          apply pow_le_pow_of_le_one hq0 (by linarith)
          have : 1 ≤ R := by exact_mod_cast hR
          nlinarith [Nat.le_self_pow two_ne_zero n]
  have hsum : ∑' j : ℕ, q ^ (j + 1) = q * (1 - q)⁻¹ := by
    rw [show (fun j : ℕ => q ^ (j + 1)) = fun j => q * q ^ j by ext j; ring, tsum_mul_left,
      tsum_geometric_of_lt_one hq0 (by linarith)]
  calc theta (dualLattice Λ) s - 1
      ≤ _ := htail
    _ ≤ ∑' j : ℕ, q ^ (j + 1) :=
        (summable_packing_series' (show 0 < s * ℓ ^ 2 by positivity) R).tsum_le_tsum hterm hgeo
    _ = q * (1 - q)⁻¹ := hsum
    _ < 1 / 3 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
        linarith

/-- Two-sided Poisson bounds for the shifted Gaussian sum. -/
lemma shifted_sum_bounds {τ : ℝ} (hτ : 0 < τ) (x : V) :
    (ZLattice.covolume Λ)⁻¹ * τ ^ (-(finrank ℝ V : ℝ) / 2) *
        (1 - (theta (dualLattice Λ) τ⁻¹ - 1)) ≤
      ∑' g : Λ, Real.exp (-π * τ * ‖x - g‖ ^ 2) ∧
    ∑' g : Λ, Real.exp (-π * τ * ‖x - g‖ ^ 2) ≤
      (ZLattice.covolume Λ)⁻¹ * τ ^ (-(finrank ℝ V : ℝ) / 2) *
        (1 + (theta (dualLattice Λ) τ⁻¹ - 1)) := by
  classical
  have hrw : ∑' g : Λ, Real.exp (-π * τ * ‖x - g‖ ^ 2) =
      ∑' g : Λ, Real.exp (-π * τ * ‖-x + g‖ ^ 2) := by
    refine tsum_congr fun g => ?_
    rw [neg_add_eq_sub, norm_sub_rev]
  rw [hrw, poisson_gaussian_shift Λ hτ (-x)]
  set a : dualLattice Λ → ℝ := fun w => Real.exp (-π * τ⁻¹ * ‖(w : V)‖ ^ 2) with ha
  set c : dualLattice Λ → ℝ := fun w => Real.cos (2 * π * inner ℝ (w : V) (-x)) with hc
  have hs : Summable a := summable_gaussian (dualLattice Λ) (inv_pos.2 hτ)
  have hsc : Summable fun w => a w * c w := by
    refine hs.of_norm_bounded (fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsi : Summable fun w : dualLattice Λ => if w = 0 then 0 else a w :=
    hs.of_nonneg_of_le (fun w => by split_ifs <;> simp [ha, (Real.exp_pos _).le])
      (fun w => by split_ifs <;> simp [ha, (Real.exp_pos _).le])
  have hsci : Summable fun w : dualLattice Λ => if w = 0 then 0 else a w * c w :=
    hs.of_norm_bounded (fun w => by
      split_ifs
      · simp [ha, (Real.exp_pos _).le]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
  have hθ : theta (dualLattice Λ) τ⁻¹ = 1 + ∑' w, if w = 0 then 0 else a w := by
    rw [theta, hs.tsum_eq_add_tsum_ite 0]
    simp [ha]
  have hS : ∑' w, a w * c w = 1 + ∑' w, if w = 0 then 0 else a w * c w := by
    rw [hsc.tsum_eq_add_tsum_ite 0]
    simp [ha, hc]
  have hup : ∑' w, (if w = 0 then 0 else a w * c w) ≤ ∑' w, if w = 0 then 0 else a w :=
    hsci.tsum_le_tsum (fun w => by
      split_ifs
      · rfl
      · exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) hsi
  have hlow : -(∑' w, if w = 0 then 0 else a w) ≤ ∑' w, (if w = 0 then 0 else a w * c w) := by
    rw [← tsum_neg]
    refine hsi.neg.tsum_le_tsum (fun w => ?_) hsci
    split_ifs
    · simp
    · have := Real.neg_one_le_cos (2 * π * inner ℝ (w : V) (-x))
      have := Real.exp_pos (-π * τ⁻¹ * ‖(w : V)‖ ^ 2)
      simp only [ha, hc]
      nlinarith
  have hC : 0 ≤ (ZLattice.covolume Λ)⁻¹ * τ ^ (-(finrank ℝ V : ℝ) / 2) :=
    mul_nonneg (inv_pos.2 (covolume_pos' Λ)).le (Real.rpow_nonneg hτ.le _)
  rw [hθ]
  simp only [add_sub_cancel_left]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hC
    rw [hS]; linarith
  · apply mul_le_mul_of_nonneg_left _ hC
    rw [hS]; linarith

omit [MeasurableSpace V] [BorelSpace V] in
/-- Summability of `g ↦ exp(-π τ ‖x - g‖²)` over the lattice. -/
lemma summable_gaussian_sub {τ : ℝ} (hτ : 0 < τ) (x : V) :
    Summable fun g : Λ => Real.exp (-π * τ * ‖x - g‖ ^ 2) := by
  have h := summable_gaussian_shift Λ hτ (-x)
  refine h.congr fun g => ?_
  rw [neg_add_eq_sub, norm_sub_rev]

/-- The numerical inequality `2 · 2^{R/2} · e^{-πR/2} < 1` for `R ≥ 1`. -/
lemma two_mul_two_rpow_mul_exp_lt_one {R : ℝ} (hR : 1 ≤ R) :
    2 * (2 : ℝ) ^ (R / 2) * Real.exp (-π * R / 2) < 1 := by
  rw [Real.rpow_def_of_pos two_pos]
  have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  conv_lhs => rw [show (2 : ℝ) * _ = Real.exp (Real.log 2) * _ from by rw [← h2]]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
  apply Real.exp_lt_exp.2
  have hl := Real.log_two_lt_d9
  have hp := Real.pi_gt_three
  nlinarith

/-- Covering radius bound: if all nonzero dual vectors have norm `≥ ℓ > 0`, every point of `V` lies
within distance `R/ℓ` of the lattice, where `R = dim V`. -/
theorem exists_mem_norm_sub_le [Nontrivial V] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hmin : ∀ w ∈ dualLattice Λ, w ≠ 0 → ℓ ≤ ‖w‖) (x : V) :
    ∃ g ∈ Λ, ‖x - g‖ ≤ finrank ℝ V / ℓ := by
  set R : ℝ := (finrank ℝ V : ℝ) with hRdef
  have hR : 1 ≤ R := by
    have : 1 ≤ finrank ℝ V := Module.finrank_pos
    rw [hRdef]; exact_mod_cast this
  have hR0 : 0 < R := by linarith
  by_contra hcon
  push_neg at hcon
  set τ := ℓ ^ 2 / R with hτdef
  have hτ : 0 < τ := by positivity
  have hτ2 : 0 < τ / 2 := half_pos hτ
  set δ := R / ℓ with hδdef
  have hτδ : τ * δ ^ 2 = R := by
    rw [hτdef, hδdef]; field_simp
  set C := (ZLattice.covolume Λ)⁻¹ with hCdef
  have hC : 0 < C := inv_pos.2 (covolume_pos' Λ)
  have e1 : theta (dualLattice Λ) τ⁻¹ - 1 < 1 / 3 :=
    dual_theta_tail_lt Λ hℓ hmin (by rw [hτdef, inv_div])
  have e2 : theta (dualLattice Λ) (τ / 2)⁻¹ - 1 < 1 / 3 := by
    refine dual_theta_tail_lt Λ hℓ hmin ?_
    rw [hτdef, show (ℓ ^ 2 / R / 2)⁻¹ = 2 * (R / ℓ ^ 2) by field_simp]
    have : 0 ≤ R / ℓ ^ 2 := by positivity
    linarith
  have lo := (shifted_sum_bounds Λ hτ x).1
  have hi := (shifted_sum_bounds Λ hτ2 x).2
  have hterm : ∑' g : Λ, Real.exp (-π * τ * ‖x - g‖ ^ 2) ≤
      Real.exp (-π * (τ / 2) * δ ^ 2) * ∑' g : Λ, Real.exp (-π * (τ / 2) * ‖x - g‖ ^ 2) := by
    rw [← tsum_mul_left]
    refine (summable_gaussian_sub Λ hτ x).tsum_le_tsum (fun g => ?_)
      ((summable_gaussian_sub Λ hτ2 x).mul_left _)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hg := (hcon g g.2).le
    have hδ0 : 0 ≤ δ := by positivity
    have : δ ^ 2 ≤ ‖x - g‖ ^ 2 := pow_le_pow_left₀ hδ0 hg 2
    have : 0 < π * τ := by positivity
    nlinarith
  set P := τ ^ (-R / 2) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hτ _
  have hP2 : (τ / 2) ^ (-R / 2) = P * (2 : ℝ) ^ (R / 2) := by
    rw [Real.div_rpow hτ.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
    congr 2; ring
  have hexp : Real.exp (-π * (τ / 2) * δ ^ 2) = Real.exp (-π * R / 2) := by
    congr 1; rw [← hτδ]; ring
  rw [hexp] at hterm
  rw [hP2] at hi
  have key : C * P * (2 / 3) < C * P * (Real.exp (-π * R / 2) * (2 : ℝ) ^ (R / 2) * (4 / 3)) := by
    have hE := Real.exp_pos (-π * R / 2)
    have h1 : C * P * (2 / 3) < C * P * (1 - (theta (dualLattice Λ) τ⁻¹ - 1)) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h3 : C * (P * (2 : ℝ) ^ (R / 2)) * (1 + (theta (dualLattice Λ) (τ / 2)⁻¹ - 1)) ≤
        C * (P * (2 : ℝ) ^ (R / 2)) * (4 / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc C * P * (2 / 3) < _ := h1
      _ ≤ _ := lo
      _ ≤ _ := hterm
      _ ≤ Real.exp (-π * R / 2) * (C * (P * (2 : ℝ) ^ (R / 2)) * (4 / 3)) :=
          mul_le_mul_of_nonneg_left (hi.trans h3) hE.le
      _ = _ := by ring
  have key' := lt_of_mul_lt_mul_left key (by positivity)
  have hlt := two_mul_two_rpow_mul_exp_lt_one hR
  nlinarith

/-- If every point is within `ρ` of the lattice, then the lattice vectors of norm `≤ 2ρ + ε` span
`V` for every `ε > 0`. -/
lemma span_short_eq_top {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (hcov : ∀ x : V, ∃ g ∈ Λ, ‖x - g‖ ≤ ρ) :
    span ℝ {v : V | v ∈ Λ ∧ ‖v‖ ≤ 2 * ρ + ε} = ⊤ := by
  set S := span ℝ {v : V | v ∈ Λ ∧ ‖v‖ ≤ 2 * ρ + ε}
  by_contra hS
  have hSo : Sᗮ ≠ ⊥ := by
    intro h
    exact hS (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨u₀, hu₀, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSo
  obtain ⟨u, huS, hu⟩ : ∃ u ∈ Sᗮ, ‖u‖ = 1 :=
    ⟨‖u₀‖⁻¹ • u₀, Submodule.smul_mem _ _ hu₀, norm_smul_inv_norm hu₀0⟩
  obtain ⟨x, hxdef⟩ : ∃ x : V, x = (ρ + ε / 2) • u := ⟨_, rfl⟩
  have hx : ‖x‖ = ρ + ε / 2 := by
    rw [hxdef, norm_smul, hu, Real.norm_of_nonneg (by linarith)]; ring
  obtain ⟨g, hg, hxg⟩ := hcov x
  have hgn : ‖g‖ ≤ 2 * ρ + ε := by
    have : ‖g‖ ≤ ‖x‖ + ‖x - g‖ := by
      calc ‖g‖ = ‖x - (x - g)‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hgS : g ∈ S := subset_span ⟨hg, hgn⟩
  have hinner : inner ℝ g x = 0 := by
    rw [hxdef, inner_smul_right, Submodule.inner_right_of_mem_orthogonal hgS huS, mul_zero]
  have hnorm : ‖x - g‖ ^ 2 = ‖x‖ ^ 2 + ‖g‖ ^ 2 := by
    rw [@norm_sub_sq_real, real_inner_comm, hinner]; ring
  have : (ρ + ε / 2) ^ 2 ≤ ρ ^ 2 := by
    have h1 : ‖x - g‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxg 2
    nlinarith [sq_nonneg ‖g‖]
  nlinarith

/-- A covering radius `ρ` bounds the top successive minimum: `λ_R(Λ) ≤ 2ρ`. -/
theorem successiveMinimum_le_two_mul {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hcov : ∀ x : V, ∃ g ∈ Λ, ‖x - g‖ ≤ ρ) :
    successiveMinimum Λ (finrank ℝ V) ≤ 2 * ρ := by
  have hbdd : BddBelow {r : ℝ | 0 ≤ r ∧
      finrank ℝ V ≤ finrank ℝ (span ℝ {v : V | v ∈ Λ ∧ ‖v‖ ≤ r})} := ⟨0, fun r hr => hr.1⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine csInf_le hbdd ⟨by linarith, ?_⟩
  rw [span_short_eq_top Λ hρ hε hcov, finrank_top]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The first minimum of a positive-rank lattice is positive and bounds all nonzero norms. -/
lemma firstMinimum_pos_and_le (hr : 0 < finrank ℝ V) :
    0 < firstMinimum Λ ∧ ∀ v ∈ Λ, v ≠ 0 → firstMinimum Λ ≤ ‖v‖ := by
  obtain ⟨ℓ, hℓ, hle⟩ := exists_pos_le_norm Λ
  obtain ⟨v₀, hv₀, hv₀0⟩ := exists_ne_zero_mem Λ hr
  have hne : {r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = r}.Nonempty := ⟨_, v₀, hv₀, hv₀0, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨v, -, -, rfl⟩
    exact norm_nonneg _
  refine ⟨lt_of_lt_of_le hℓ (le_csInf hne ?_), fun v hv hv0 => csInf_le hbdd ⟨v, hv, hv0, rfl⟩⟩
  rintro r ⟨v, hv, hv0, rfl⟩
  exact hle ⟨v, hv⟩ (fun h => hv0 (congrArg Subtype.val h))

/-- **V.06 (coarse Euclidean transference).** For a full lattice of rank `R ≥ 1`,
`λ_R(Λ) λ₁(Λ^#) ≤ 2R`. -/
theorem transference (hr : 0 < finrank ℝ V) :
    successiveMinimum Λ (finrank ℝ V) * firstMinimum (dualLattice Λ) ≤ 2 * finrank ℝ V := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hr
  have hrd : 0 < finrank ℝ V := hr
  obtain ⟨hℓ, hle⟩ := firstMinimum_pos_and_le (dualLattice Λ) hrd
  set ℓ := firstMinimum (dualLattice Λ)
  have hcov := exists_mem_norm_sub_le Λ hℓ hle
  have hs := successiveMinimum_le_two_mul Λ (by positivity) hcov
  calc successiveMinimum Λ (finrank ℝ V) * ℓ ≤ 2 * (finrank ℝ V / ℓ) * ℓ :=
        mul_le_mul_of_nonneg_right hs hℓ.le
    _ = 2 * finrank ℝ V := by field_simp

end ArithCoh
