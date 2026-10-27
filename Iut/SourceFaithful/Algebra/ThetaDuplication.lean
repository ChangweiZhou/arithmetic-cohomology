import Iut.SourceFaithful.Algebra.AristotleTask1
import Iut.SourceFaithful.Algebra.ThetaTripleProduct

/-!
# PART 1 — Exact theta duplication / coarse identity-divisor factorization

Kernel namespace `GateAKernels.ThetaDuplication`.

Setting: `K` a complete nontrivially normed field with ultrametric norm, `Q ≠ 0`, `‖Q‖ < 1`,
`q = Q^2`.  Pinned theta `θ_t(z) = ∑_{n∈ℤ} t^(n(n+1)/2) z^n` (`GateAKernels.Task1.theta`),
odd theta `H_q(u) = u θ_q(-u²)` (`GateAKernels.Task1.thetaOdd`), Euler constant
`C_t = ∏_{m≥1}(1 - t^m)` (`GateAKernels.ThetaTriple.euler`), and `D_Q(u) = u θ_Q(-u)`.

Main results:
* `euler_sq_ne_zero` / `ThetaTriple.euler_ne_zero`: the Euler constants are nonzero units.
* `theta_duplication`: `C_q θ_Q(u) θ_Q(-u) = C_Q² θ_q(-u²)` for every `u ≠ 0`
  (a multiplied identity, so it holds also at the zeros).
* `H_D_relation`: `C_q · D_Q(u) · D_Q(-u) = -(C_Q²) · u · H_q(u)`.
* `theta_eq_zero_iff`: for `v ≠ 0`, `θ_Q(v) = 0 ↔ v ∈ -Q^ℤ`.
* `theta_dup_eq_zero_iff`, `H_eq_zero_iff`: for `u ≠ 0`,
  `θ_q(-u²) = 0 ↔ H_q(u) = 0 ↔ u ∈ Q^ℤ ∨ u ∈ -Q^ℤ`.

Characteristic zero is NOT needed for any of these statements and is not assumed.
-/

noncomputable section

namespace GateAKernels.ThetaDuplication

open Filter Topology Finset GateAKernels.Task1 GateAKernels.ThetaTriple

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- `D_Q(u) = u θ_Q(-u)`. -/
noncomputable def Dsig (Q u : K) : K := u * theta Q (-u)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem norm_sq_lt_one {Q : K} (hQ : ‖Q‖ < 1) : ‖Q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by norm_num)

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Termwise pairing of the `±u` triple-product factors. -/
theorem tripleFactor_mul_neg (Q u : K) (hu : u ≠ 0) (m : ℕ) :
    tripleFactor Q u m * tripleFactor Q (-u) m = tripleFactor (Q ^ 2) (-u ^ 2) m := by
  unfold tripleFactor
  field_simp
  ring

/-- **Exact theta duplication** (multiplied form, valid at the zeros as well). -/
theorem theta_duplication (Q u : K) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hu : u ≠ 0) :
    euler (Q ^ 2) * theta Q u * theta Q (-u) = euler Q ^ 2 * theta (Q ^ 2) (-u ^ 2) := by
  rw [jacobi_triple_product Q u hQ0 hQ hu, jacobi_triple_product Q (-u) hQ0 hQ (neg_ne_zero.mpr hu),
    jacobi_triple_product (Q ^ 2) (-u ^ 2) (pow_ne_zero _ hQ0) (norm_sq_lt_one hQ)
      (neg_ne_zero.mpr (pow_ne_zero _ hu))]
  have hprod : (∏' m, tripleFactor Q u m) * (∏' m, tripleFactor Q (-u) m) =
      ∏' m, tripleFactor (Q ^ 2) (-u ^ 2) m := by
    rw [← (multipliable_tripleFactor Q u hQ).tprod_mul (multipliable_tripleFactor Q (-u) hQ)]
    exact tprod_congr fun m => tripleFactor_mul_neg Q u hu m
  rw [← hprod]
  ring

/-- **Relation between `H_q` and `D_Q(u) D_Q(-u)`**, every Euler factor, monomial and sign kept:
`C_q · D_Q(u) · D_Q(-u) = -(C_Q²) · u · H_q(u)`. -/
theorem H_D_relation (Q u : K) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hu : u ≠ 0) :
    euler (Q ^ 2) * (Dsig Q u * Dsig Q (-u)) = -(euler Q ^ 2) * u * thetaOdd (Q ^ 2) u := by
  have h := theta_duplication Q u hQ0 hQ hu
  unfold Dsig thetaOdd
  rw [neg_neg]
  linear_combination (-u ^ 2) * h

omit [CompleteSpace K] in
/-- Shift invariance of the zero locus: `θ_Q(Q^k v) = 0 ↔ θ_Q(v) = 0`. -/
theorem theta_zpow_mul_eq_zero_iff (Q v : K) (hQ0 : Q ≠ 0) (hv : v ≠ 0) (k : ℤ) :
    theta Q (Q ^ k * v) = 0 ↔ theta Q v = 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hne : Q ^ (k : ℤ) * v ≠ 0 := mul_ne_zero (zpow_ne_zero _ hQ0) hv
    rw [zpow_add_one₀ hQ0, show Q ^ (k : ℤ) * Q * v = Q * (Q ^ (k : ℤ) * v) by ring,
      theta_shift Q _ hQ0 hne, mul_eq_zero, ih]
    simp [hQ0, hv]
  | pred k ih =>
    have hne : Q ^ (-(k : ℤ) - 1) * v ≠ 0 := mul_ne_zero (zpow_ne_zero _ hQ0) hv
    have e : Q ^ (-(k : ℤ)) * v = Q * (Q ^ (-(k : ℤ) - 1) * v) := by
      rw [← mul_assoc, ← zpow_one_add₀ hQ0]; ring_nf
    rw [e, theta_shift Q _ hQ0 hne, mul_eq_zero,
      or_iff_right (inv_ne_zero (mul_ne_zero hQ0 hne))] at ih
    exact ih

/-- `θ_Q(-1) = 0`: the `m = 0` factor of the triple product vanishes. -/
theorem theta_neg_one (Q : K) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) : theta Q (-1) = 0 := by
  rw [jacobi_triple_product Q (-1) hQ0 hQ (by norm_num),
    hasProd_eq_zero_of_factor (multipliable_tripleFactor Q (-1) hQ).hasProd (i := 0)
      (by simp [tripleFactor]), mul_zero]

/-- On the fundamental annulus `‖Q‖ < ‖w‖ ≤ 1`: `θ_Q(w) = (1 + w⁻¹) · G` with `‖G‖ = 1`. -/
theorem theta_annulus_factor (Q w : K) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hw1 : ‖Q‖ < ‖w‖) (hw2 : ‖w‖ ≤ 1) : ∃ G : K, ‖G‖ = 1 ∧ theta Q w = (1 + w⁻¹) * G := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg Q).trans_lt hw1)
  have ha := norm_nonneg Q
  have hshift : Multipliable (fun m => tripleFactor Q w (m + 1)) := by
    have e : (fun m => tripleFactor Q w (m + 1)) =
        fun m => (1 + Q ^ (m + 2) * w) * (1 + Q ^ (m + 1) * w⁻¹) := by
      funext m; simp [tripleFactor]
    rw [e]
    refine multipliable_pair (cx := ‖Q‖ ^ 2 * ‖w‖) (cy := ‖Q‖ * ‖w⁻¹‖) ha hQ (fun m => ?_)
      (fun m => ?_)
    · rw [norm_mul, norm_pow]; exact le_of_eq (by ring)
    · rw [norm_mul, norm_pow]; exact le_of_eq (by ring)
  have hX : ‖∏' m, tripleFactor Q w (m + 1)‖ = 1 := by
    refine norm_tprod_eq_one hshift fun m => ?_
    simp only [tripleFactor]
    refine norm_pair_eq_one ?_ ?_
    · rw [norm_mul, norm_pow]
      calc ‖Q‖ ^ (m + 1 + 1) * ‖w‖ ≤ ‖Q‖ ^ (m + 1 + 1) * 1 :=
            mul_le_mul_of_nonneg_left hw2 (pow_nonneg ha _)
        _ < 1 := by rw [mul_one]; exact pow_lt_one₀ ha hQ (by omega)
    · rw [norm_mul, norm_pow, norm_inv, ← div_eq_mul_inv, div_lt_one (ha.trans_lt hw1)]
      exact (pow_le_of_le_one ha hQ.le (by omega)).trans_lt hw1
  have h1 : ‖1 + Q * w‖ = 1 := by
    refine norm_one_add_of_norm_lt_one ?_
    rw [norm_mul]
    calc ‖Q‖ * ‖w‖ ≤ ‖Q‖ * 1 := mul_le_mul_of_nonneg_left hw2 ha
      _ < 1 := by rwa [mul_one]
  have h0 : tripleFactor Q w 0 = (1 + Q * w) * (1 + w⁻¹) := by simp [tripleFactor]
  refine ⟨euler Q * (1 + Q * w) * ∏' m, tripleFactor Q w (m + 1), ?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_euler Q hQ, h1, hX]; norm_num
  · rw [jacobi_triple_product Q w hQ0 hQ hw0, tprod_eq_zero_mul' hshift, h0]; ring

/-- **Simple vanishing, quantitatively**: on the annulus `‖Q‖ < ‖w‖ ≤ 1`,
`‖θ_Q(w)‖ = ‖1 + w⁻¹‖`. -/
theorem norm_theta_annulus (Q w : K) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hw1 : ‖Q‖ < ‖w‖) (hw2 : ‖w‖ ≤ 1) : ‖theta Q w‖ = ‖1 + w⁻¹‖ := by
  obtain ⟨G, hG, h⟩ := theta_annulus_factor Q w hQ0 hQ hw1 hw2
  rw [h, norm_mul, hG, mul_one]

/-- On the fundamental annulus `‖Q‖ < ‖w‖ ≤ 1`, `θ_Q(w) = 0 ↔ w = -1`. -/
theorem theta_eq_zero_iff_of_annulus (Q w : K) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hw1 : ‖Q‖ < ‖w‖) (hw2 : ‖w‖ ≤ 1) : theta Q w = 0 ↔ w = -1 := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg Q).trans_lt hw1)
  rw [← norm_eq_zero, norm_theta_annulus Q w hQ0 hQ hw1 hw2, norm_eq_zero]
  constructor
  · intro h; field_simp at h; linear_combination h
  · intro h; rw [h]; norm_num

/-- **Zero set of `θ_Q`.** For `v ≠ 0`, `θ_Q(v) = 0 ↔ v ∈ -Q^ℤ`. -/
theorem theta_eq_zero_iff (Q v : K) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hv : v ≠ 0) :
    theta Q v = 0 ↔ ∃ k : ℤ, v = -Q ^ k := by
  constructor
  · intro h
    have ha : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr hv) (one_lt_inv₀ ha |>.mpr hQ)
    set w := Q ^ (n + 1) * v with hw
    have hnorm : ‖w‖ = ‖Q‖ ^ (n + 1) * ‖v‖ := by rw [hw, norm_mul, norm_zpow]
    have hw1 : ‖Q‖ < ‖w‖ := by
      rw [hnorm]
      have := mul_lt_mul_of_pos_left hn1 (zpow_pos ha (n + 1))
      rwa [inv_zpow', ← zpow_add₀ ha.ne', show n + 1 + -n = 1 by ring, zpow_one] at this
    have hw2 : ‖w‖ ≤ 1 := by
      rw [hnorm]
      have := mul_le_mul_of_nonneg_left hn2 (zpow_pos ha (n + 1)).le
      rwa [inv_zpow', ← zpow_add₀ ha.ne', add_neg_cancel, zpow_zero] at this
    have hw0 : theta Q w = 0 := (theta_zpow_mul_eq_zero_iff Q v hQ0 hv (n + 1)).mpr h
    have := (theta_eq_zero_iff_of_annulus Q w hQ0 hQ hw1 hw2).mp hw0
    refine ⟨-(n + 1), ?_⟩
    rw [hw] at this
    rw [zpow_neg]
    field_simp
    linear_combination this
  · rintro ⟨k, rfl⟩
    rw [show -Q ^ k = Q ^ k * (-1) by ring, theta_zpow_mul_eq_zero_iff Q _ hQ0 (by norm_num) k]
    exact theta_neg_one Q hQ0 hQ

/-- **Pullback zero divisor under `u ↦ u²`.** For `u ≠ 0`,
`θ_q(-u²) = 0 ↔ u ∈ Q^ℤ ∨ u ∈ -Q^ℤ` (coarse identity divisor plus its two-torsion translate). -/
theorem theta_dup_eq_zero_iff (Q u : K) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hu : u ≠ 0) :
    theta (Q ^ 2) (-u ^ 2) = 0 ↔ ∃ k : ℤ, u = Q ^ k ∨ u = -Q ^ k := by
  have h := theta_duplication Q u hQ0 hQ hu
  have hC : euler Q ^ 2 ≠ 0 := pow_ne_zero _ (euler_ne_zero Q hQ)
  have hCq : euler (Q ^ 2) ≠ 0 := euler_ne_zero _ (norm_sq_lt_one hQ)
  constructor
  · intro h0
    rw [h0, mul_zero, mul_assoc, mul_eq_zero, mul_eq_zero] at h
    rcases h with h | h | h
    · exact absurd h hCq
    · obtain ⟨k, hk⟩ := (theta_eq_zero_iff Q u hQ0 hQ hu).mp h
      exact ⟨k, Or.inr hk⟩
    · obtain ⟨k, hk⟩ := (theta_eq_zero_iff Q (-u) hQ0 hQ (neg_ne_zero.mpr hu)).mp h
      exact ⟨k, Or.inl (by linear_combination -hk)⟩
  · rintro ⟨k, hk | hk⟩
    · have : theta Q (-u) = 0 :=
        (theta_eq_zero_iff Q (-u) hQ0 hQ (neg_ne_zero.mpr hu)).mpr ⟨k, by rw [hk]⟩
      rw [this, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hC
    · have : theta Q u = 0 := (theta_eq_zero_iff Q u hQ0 hQ hu).mpr ⟨k, hk⟩
      rw [this, mul_zero, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hC

/-- The same zero set for `H_q(u) = u θ_q(-u²)`. -/
theorem H_eq_zero_iff (Q u : K) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hu : u ≠ 0) :
    thetaOdd (Q ^ 2) u = 0 ↔ ∃ k : ℤ, u = Q ^ k ∨ u = -Q ^ k := by
  rw [thetaOdd, mul_eq_zero, or_iff_right hu, theta_dup_eq_zero_iff Q u hQ0 hQ hu]

end GateAKernels.ThetaDuplication

-- Declaration audits for the local pinned-4.32 port.
#print axioms GateAKernels.ThetaDuplication.Dsig
#print axioms GateAKernels.ThetaDuplication.norm_sq_lt_one
#print axioms GateAKernels.ThetaDuplication.tripleFactor_mul_neg
#print axioms GateAKernels.ThetaDuplication.theta_duplication
#print axioms GateAKernels.ThetaDuplication.H_D_relation
#print axioms GateAKernels.ThetaDuplication.theta_zpow_mul_eq_zero_iff
#print axioms GateAKernels.ThetaDuplication.theta_neg_one
#print axioms GateAKernels.ThetaDuplication.theta_annulus_factor
#print axioms GateAKernels.ThetaDuplication.norm_theta_annulus
#print axioms GateAKernels.ThetaDuplication.theta_eq_zero_iff_of_annulus
#print axioms GateAKernels.ThetaDuplication.theta_eq_zero_iff
#print axioms GateAKernels.ThetaDuplication.theta_dup_eq_zero_iff
#print axioms GateAKernels.ThetaDuplication.H_eq_zero_iff
