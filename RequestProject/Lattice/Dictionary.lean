module

public import RequestProject.Lattice.Transference
public import RequestProject.Lattice.Generators
public import RequestProject.Lattice.NoGo

/-!
# The vanishing–generation dictionary (V.08)

For positive-rank lattices `Λ_n` of polynomially bounded rank, double-exponential decay of the
dual theta number `h⁰_θ(Λ_n^#)` is equivalent to the existence of exponentially small integral
generating families of `Λ_n`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real Filter Topology

namespace ArithCoh

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- A lower bound on all nonzero norms is a lower bound on the first minimum. -/
lemma le_firstMinimum {b : ℝ} {v₀ : V} (hv₀ : v₀ ∈ Λ) (hv₀0 : v₀ ≠ 0)
    (h : ∀ v ∈ Λ, v ≠ 0 → b ≤ ‖v‖) : b ≤ firstMinimum Λ :=
  le_csInf ⟨_, v₀, hv₀, hv₀0, rfl⟩ (by rintro r ⟨v, hv, hv0, rfl⟩; exact h v hv hv0)

/-- A nonzero lattice vector `w` contributes `1 + 2 e^{-π t ‖w‖²}` (from `0, ±w`) to `Θ_Λ(t)`. -/
lemma one_add_two_mul_exp_le_theta {t : ℝ} (ht : 0 < t) {w : V} (hw : w ∈ Λ) (hw0 : w ≠ 0) :
    1 + 2 * Real.exp (-π * t * ‖w‖ ^ 2) ≤ theta Λ t := by
  classical
  have hs := summable_gaussian Λ ht
  have hne1 : (0 : Λ) ≠ ⟨w, hw⟩ := fun h => hw0 (congrArg Subtype.val h).symm
  have hne2 : (0 : Λ) ≠ ⟨-w, Λ.neg_mem hw⟩ := fun h =>
    hw0 (neg_eq_zero.mp (congrArg Subtype.val h).symm)
  have hne3 : (⟨w, hw⟩ : Λ) ≠ ⟨-w, Λ.neg_mem hw⟩ := by
    intro h
    have hww : w = -w := congrArg Subtype.val h
    apply hw0
    have h2 : (2 : ℝ) • w = 0 := by
      rw [two_smul]; nth_rewrite 2 [hww]; exact add_neg_cancel w
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h1 := hs.sum_le_tsum ({0, ⟨w, hw⟩, ⟨-w, Λ.neg_mem hw⟩} : Finset Λ)
    (fun _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at h1
  simp only [ZeroMemClass.coe_zero, norm_zero, norm_neg] at h1
  have : Real.exp (-π * t * 0 ^ 2) = 1 := by simp
  rw [this] at h1
  unfold theta
  linarith

/-- If `h⁰_θ(Λ^#) ≤ e^{-E}` with `E ≥ 1`, then every nonzero dual vector satisfies
`‖w‖² ≥ E/(2π)`. -/
lemma norm_sq_ge_of_h0_dual_le {E : ℝ} (hE : 1 ≤ E)
    (hh : h0 (dualLattice Λ) ≤ Real.exp (-E)) {w : V} (hw : w ∈ dualLattice Λ) (hw0 : w ≠ 0) :
    E / (2 * π) ≤ ‖w‖ ^ 2 := by
  set y := Real.exp (-π * 1 * ‖w‖ ^ 2) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := by
    rw [hy, Real.exp_le_one_iff]
    have : 0 ≤ π * ‖w‖ ^ 2 := by positivity
    nlinarith
  have hθ := one_add_two_mul_exp_le_theta (dualLattice Λ) one_pos hw hw0
  have hlog : Real.log (1 + 2 * y) ≤ Real.exp (-E) :=
    (Real.log_le_log (by positivity) hθ).trans hh
  have hlow := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 2 * y by positivity)
  have h23 : 2 * y / 3 ≤ 1 - (1 + 2 * y)⁻¹ := by
    rw [show 1 - (1 + 2 * y)⁻¹ = 2 * y / (1 + 2 * y) by field_simp; ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hyE : y ≤ 3 / 2 * Real.exp (-E) := by linarith
  have hlogy : -π * 1 * ‖w‖ ^ 2 ≤ Real.log (3 / 2) + -E := by
    have := Real.log_le_log hy0 hyE
    rw [hy, Real.log_exp, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    exact this
  have hl32 : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- If all nonzero dual vectors have norm `≥ ℓ > 0`, then `Λ` has a finite integral generating
family of vectors of norm at most `R (2R + 1)/ℓ`, where `R = dim V`. -/
lemma generators_of_dual_min [Nontrivial V] [MeasurableSpace V] [BorelSpace V] {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hmin : ∀ w ∈ dualLattice Λ, w ≠ 0 → ℓ ≤ ‖w‖) :
    ∃ S : Finset V, (↑S ⊆ (Λ : Set V)) ∧
      (∀ s ∈ S, ‖s‖ ≤ finrank ℝ V * ((2 * finrank ℝ V + 1) / ℓ)) ∧
      span ℤ (S : Set V) = Λ := by
  classical
  have hcov := exists_mem_norm_sub_le Λ hℓ hmin
  have hspan := span_short_eq_top Λ (ρ := finrank ℝ V / ℓ) (ε := 1 / ℓ) (by positivity)
    (by positivity) hcov
  set T := {v : V | v ∈ Λ ∧ ‖v‖ ≤ 2 * (finrank ℝ V / ℓ) + 1 / ℓ}
  obtain ⟨B, hBT, hBspan, hBli⟩ := exists_linearIndependent ℝ T
  have hBfin : B.Finite := LinearIndependent.setFinite hBli
  letI : Fintype B := hBfin.fintype
  have hcard : Fintype.card B = finrank ℝ V := by
    have h1 := finrank_span_set_eq_card (R := ℝ) (s := B) hBli
    rw [hBspan, hspan, finrank_top, Set.toFinset_card] at h1
    exact h1.symm
  have hb : ∀ i : B, ‖(i : V)‖ ≤ (2 * finrank ℝ V + 1) / ℓ := by
    intro i
    have := (hBT i.2).2
    rw [add_div, mul_div_assoc]
    exact this
  exact generators_of_independent Λ (fun i : B => (i : V)) hcard hBli (fun i => (hBT i.2).1) hb

end General

/-- A positive sequence which is eventually bounded below by a positive constant is bounded below by
a positive constant everywhere. -/
lemma exists_pos_forall_le_of_eventually {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, c ≤ f n) : ∃ c' > 0, ∀ n, c' ≤ f n := by
  suffices H : ∀ N : ℕ, ∀ c > 0, (∀ n ≥ N, c ≤ f n) → ∃ c' > 0, ∀ n, c' ≤ f n by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact H N c hc hN
  intro N
  induction N with
  | zero => intro c hc hN; exact ⟨c, hc, fun n => hN n (Nat.zero_le n)⟩
  | succ N ih =>
    intro c hc hN
    refine ih (min c (f N)) (lt_min hc (hf N)) fun n hn => ?_
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hN n hlt)

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

section Dictionary

variable (R : ℕ → ℕ) (hR1 : ∀ n, 1 ≤ R n) (A : ℝ) (p : ℕ)
  (hRpoly : ∀ n, (R n : ℝ) ≤ A * ((n : ℝ) + 1) ^ p)
  (Λ : ∀ n, Submodule ℤ (𝔼 (R n))) [∀ n, DiscreteTopology (Λ n)] [∀ n, IsZLattice ℝ (Λ n)]

include hR1 hRpoly in
/-- **V.08, generation ⇒ vanishing.** Exponentially small generating families force
double-exponential decay of `h⁰_θ(Λ_n^#)`. -/
theorem vanishing_of_generation
    (h : ∃ δ > 0, ∀ᶠ n in atTop, ∃ S : Finset (𝔼 (R n)), (↑S ⊆ (Λ n : Set (𝔼 (R n)))) ∧
      span ℤ (S : Set (𝔼 (R n))) = Λ n ∧ ∀ s ∈ S, ‖s‖ ≤ Real.exp (-(δ * n))) :
    ∃ κ > 0, ∀ᶠ n in atTop, h0 (dualLattice (Λ n)) ≤ Real.exp (-Real.exp (κ * n)) := by
  obtain ⟨δ, hδ, hev⟩ := h
  have hr : ∀ n, 0 < finrank ℝ (𝔼 (R n)) := fun n => by simpa using hR1 n
  set f : ℕ → ℝ := fun n => firstMinimum (dualLattice (Λ n)) * Real.exp (-(δ * n)) with hfdef
  have hf : ∀ n, 0 < f n := fun n =>
    mul_pos (firstMinimum_pos_and_le (dualLattice (Λ n)) (hr n)).1 (Real.exp_pos _)
  have hevf : ∀ᶠ n in atTop, 1 ≤ f n := by
    filter_upwards [hev] with n ⟨S, _, hSspan, hSb⟩
    obtain ⟨w₀, hw₀, hw₀0⟩ := exists_ne_zero_mem (dualLattice (Λ n)) (hr n)
    have hspanR : span ℝ (S : Set (𝔼 (R n))) = ⊤ := by
      have := IsZLattice.span_top (K := ℝ) (L := Λ n)
      rw [← hSspan, Submodule.span_span_of_tower] at this
      exact this
    have hlow : Real.exp (δ * n) ≤ firstMinimum (dualLattice (Λ n)) := by
      refine le_firstMinimum _ hw₀ hw₀0 fun v hv hv0 => ?_
      have := generators_dual_minimum (S := (S : Set (𝔼 (R n)))) (Real.exp_pos (-(δ * n))) hSb hspanR
        (by rw [hSspan]; exact hv) hv0
      rwa [Real.exp_neg, inv_inv] at this
    show 1 ≤ firstMinimum (dualLattice (Λ n)) * Real.exp (-(δ * n))
    calc (1 : ℝ) = Real.exp (δ * n) * Real.exp (-(δ * n)) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le
  obtain ⟨c, hc, hcf⟩ := exists_pos_forall_le_of_eventually hf one_pos hevf
  refine ⟨δ, hδ, ?_⟩
  refine theta_vanishing_of_first_minimum R hR1 A p hRpoly (fun n => dualLattice (Λ n)) hc hδ
    (fun n v hv hv0 => ?_) (by linarith)
  have h1 := hcf n
  have h2 := (firstMinimum_pos_and_le (dualLattice (Λ n)) (hr n)).2 v hv hv0
  calc c * Real.exp (δ * n) ≤ f n * Real.exp (δ * n) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = firstMinimum (dualLattice (Λ n)) := by
        rw [hfdef, mul_assoc, ← Real.exp_add]; simp
    _ ≤ ‖v‖ := h2

include hR1 hRpoly in
/-- **V.08, vanishing ⇒ generation.** Double-exponential decay of `h⁰_θ(Λ_n^#)` forces
exponentially small integral generating families of `Λ_n`. -/
theorem generation_of_vanishing
    (h : ∃ κ > 0, ∀ᶠ n in atTop, h0 (dualLattice (Λ n)) ≤ Real.exp (-Real.exp (κ * n))) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∃ S : Finset (𝔼 (R n)), (↑S ⊆ (Λ n : Set (𝔼 (R n)))) ∧
      span ℤ (S : Set (𝔼 (R n))) = Λ n ∧ ∀ s ∈ S, ‖s‖ ≤ Real.exp (-(δ * n)) := by
  obtain ⟨κ, hκ, hev⟩ := h
  refine ⟨κ / 4, by positivity, ?_⟩
  have hpoly := eventually_poly_le_exp (3 * A ^ 2 * √(2 * π)) (2 * p)
    (show 0 < κ / 4 by positivity)
  filter_upwards [hev, hpoly] with n hn hpn
  haveI : Nontrivial (𝔼 (R n)) := by
    have : 0 < finrank ℝ (𝔼 (R n)) := by simpa using hR1 n
    exact Module.nontrivial_of_finrank_pos this
  set E := Real.exp (κ * n) with hEdef
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  set ℓ := Real.exp (κ * n / 2) / √(2 * π) with hℓdef
  have hsq : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hℓ : 0 < ℓ := by positivity
  have hℓsq : ℓ ^ 2 = E / (2 * π) := by
    rw [hℓdef, div_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, hEdef]
    congr 2; push_cast; ring
  have hmin : ∀ w ∈ dualLattice (Λ n), w ≠ 0 → ℓ ≤ ‖w‖ := by
    intro w hw hw0
    have := norm_sq_ge_of_h0_dual_le (Λ n) hE hn hw hw0
    rw [← hℓsq] at this
    exact (pow_le_pow_iff_left₀ hℓ.le (norm_nonneg _) two_ne_zero).1 this
  obtain ⟨S, hSΛ, hSb, hSspan⟩ := generators_of_dual_min (Λ n) hℓ hmin
  refine ⟨S, hSΛ, hSspan, fun s hs => (hSb s hs).trans ?_⟩
  rw [finrank_euclideanSpace_fin]
  set r : ℝ := (R n : ℝ) with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact_mod_cast hR1 n
  have hrA : r ≤ A * ((n : ℝ) + 1) ^ p := hRpoly n
  have hr2 : r * (2 * r + 1) ≤ 3 * A ^ 2 * ((n : ℝ) + 1) ^ (2 * p) := by
    have : r ^ 2 ≤ (A * ((n : ℝ) + 1) ^ p) ^ 2 := pow_le_pow_left₀ (by linarith) hrA 2
    rw [mul_pow, ← pow_mul, mul_comm p 2] at this
    nlinarith
  have hexp : Real.exp (-(κ / 4 * n)) = Real.exp (κ / 4 * n) * Real.exp (-(κ * n / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp, ← mul_div_assoc, div_le_iff₀ hℓ, hℓdef, mul_div_assoc', mul_assoc,
    ← Real.exp_add, show -(κ * n / 2) + κ * n / 2 = 0 by ring, Real.exp_zero, mul_one,
    le_div_iff₀ hsq]
  calc r * (2 * r + 1) * √(2 * π) ≤ 3 * A ^ 2 * ((n : ℝ) + 1) ^ (2 * p) * √(2 * π) :=
        mul_le_mul_of_nonneg_right hr2 hsq.le
    _ = 3 * A ^ 2 * √(2 * π) * ((n : ℝ) + 1) ^ (2 * p) := by ring
    _ ≤ Real.exp (κ / 4 * n) := hpn

include hR1 hRpoly in
/-- **V.08 (vanishing–generation dictionary).** For positive-rank lattices `Λ_n ⊂ ℝ^{R_n}` of
polynomially bounded rank, the following are equivalent:
1. `h⁰_θ(Λ_n^#) ≤ exp(-e^{κ n})` for all large `n`, for some `κ > 0`;
2. `Λ_n` has a finite integral generating family of vectors of norm `≤ e^{-δ n}` for all large
   `n`, for some `δ > 0`. -/
theorem vanishing_generation_iff :
    (∃ κ > 0, ∀ᶠ n in atTop, h0 (dualLattice (Λ n)) ≤ Real.exp (-Real.exp (κ * n))) ↔
    (∃ δ > 0, ∀ᶠ n in atTop, ∃ S : Finset (𝔼 (R n)), (↑S ⊆ (Λ n : Set (𝔼 (R n)))) ∧
      span ℤ (S : Set (𝔼 (R n))) = Λ n ∧ ∀ s ∈ S, ‖s‖ ≤ Real.exp (-(δ * n))) :=
  ⟨generation_of_vanishing R hR1 A p hRpoly Λ, vanishing_of_generation R hR1 A p hRpoly Λ⟩

end Dictionary

end ArithCoh
