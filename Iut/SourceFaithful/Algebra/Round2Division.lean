import Iut.SourceFaithful.Algebra.DivisionThetaMultiplication
import Iut.SourceFaithful.Algebra.ThetaDuplication
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
/-!
# Gate A residual round 2, Part 4: the Tate coordinate derivative and the multiplied `ψ₂`/`D` identity

Kernel namespace `GateAKernels.Round2.Division`.  Everything is over an arbitrary complete
nontrivially normed **ultrametric** field `K` (no real/complex differentiation theorem is used;
characteristic `0` is not needed for these statements).

Pinned objects:
* `xTerm q t m = q^m t / (1 - q^m t)²`, `yTerm q t m = (q^m t)² / (1 - q^m t)³` (`m ∈ ℤ`);
* `s1 q = ∑_{k≥1} k q^k / (1 - q^k)`;
* `Xq q t = ∑_{m∈ℤ} xTerm q t m - 2 s1`, `Yq q t = ∑_{m∈ℤ} yTerm q t m + s1`;
* `θ_q` is `GateAKernels.Task1.theta`, `C_q` is `GateAKernels.ThetaTriple.euler`,
  `D_q(t) = t θ_q(-t)` is `GateAKernels.DivisionThetaMultiplication.Dmul`.

Main results:
* `hasDerivAt_Xq` / `mul_deriv_Xq` : for `0 < ‖q‖ < 1`, `t ≠ 0`, `t ∉ q^ℤ`,
  **`t · X_q'(t) = 2 Y_q(t) + X_q(t)`**, a genuine `HasDerivAt` statement.  The proof writes
  `X_q(s) - X_q(t) = (s - t) · Q(s,t)` with an explicit convergent rational slope series `Q`, shows that
  on an explicit ultrametric ball all denominators have *constant* norm, and gets continuity of `Q`
  from a summable uniform bound.
* `continuousAt_theta` : `θ_q` is continuous at every `z ≠ 0` (ultrametric uniform bound).
* `psi2_D_identity` : from the supplied difference lemma (taken as an explicit hypothesis, exactly in
  the multiplied form stated by the user, see `DifferenceLemma`) and the proved `D_q'(1) = C_q³`,
  the diagonal limit gives, for every `t ≠ 0` outside `q^ℤ`,
  **`(2 Y_q(t) + X_q(t)) · D_q(t)⁴ = - C_q⁹ · t · D_q(t²)`**.  This is multiplied: it holds also at
  `t = -1` etc., where both `D_q(t²)` and `ψ₂ = 2Y + X` vanish.
* `psi2_H_identity` (`C_q⁹ H_q(u²) = -ψ₂ H_q(u)⁴`), `diff_H`, `three_term_H` (elliptic-net relation,
  no division by `ψ₂`), `thetaOdd_inv`, `thetaOdd_ne_zero`, `multiplication_n_one`, and
  `W3_formula` : `C_q^24 H_q(u³) = ψ₂(P)² (X_q(u²) - X_q(u⁴)) H_q(u)⁹`.
* NOT proved here: the Weierstrass equation for `(X_q, Y_q)` and the duplication formula
  `X_q(u⁴) = x(2P)`, hence not the odd multiplication theorem for `n ≥ 3` (see the report).
-/



namespace GateAKernels.Round2.Division

open Filter Topology GateAKernels.Task1 GateAKernels.ThetaTriple
  GateAKernels.DivisionThetaMultiplication

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Summand of `X_q`: `q^m t / (1 - q^m t)²`. -/
noncomputable def xTerm (q t : K) (m : ℤ) : K := q ^ m * t / (1 - q ^ m * t) ^ 2

/-- Summand of `Y_q`: `(q^m t)² / (1 - q^m t)³`. -/
noncomputable def yTerm (q t : K) (m : ℤ) : K := (q ^ m * t) ^ 2 / (1 - q ^ m * t) ^ 3

/-- `s₁ = ∑_{k≥1} k q^k/(1-q^k)`. -/
noncomputable def s1 (q : K) : K := ∑' k : ℕ, ((k + 1 : ℕ) : K) * q ^ (k + 1) / (1 - q ^ (k + 1))

/-- Tate coordinate `X_q(t) = ∑_{m∈ℤ} q^m t/(1-q^m t)² - 2 s₁`. -/
noncomputable def Xq (q t : K) : K := (∑' m : ℤ, xTerm q t m) - 2 * s1 q

/-- Tate coordinate `Y_q(t) = ∑_{m∈ℤ} (q^m t)²/(1-q^m t)³ + s₁`. -/
noncomputable def Yq (q t : K) : K := (∑' m : ℤ, yTerm q t m) + s1 q

/-- The exact difference quotient of `xTerm` (in the variable `t`). -/
noncomputable def slopeTerm (q s t : K) (m : ℤ) : K :=
  q ^ m * (1 - (q ^ m * s) * (q ^ m * t)) / ((1 - q ^ m * s) ^ 2 * (1 - q ^ m * t) ^ 2)

/-! ### Rational identities for the summands -/

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem xTerm_sub (q s t : K) (m : ℤ) (hs : 1 - q ^ m * s ≠ 0) (ht : 1 - q ^ m * t ≠ 0) :
    xTerm q s m - xTerm q t m = (s - t) * slopeTerm q s t m := by
  unfold xTerm slopeTerm
  field_simp
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem slopeTerm_diag (q t : K) (m : ℤ) (ht : 1 - q ^ m * t ≠ 0) :
    t * slopeTerm q t t m = 2 * yTerm q t m + xTerm q t m := by
  unfold slopeTerm yTerm xTerm
  generalize q ^ m = c at ht ⊢
  generalize hd : 1 - c * t = d at ht
  have hct : c * t = 1 - d := by rw [← hd]; ring
  rw [hct, show t * (c * (1 - (1 - d) * (1 - d)) / (d ^ 2 * d ^ 2)) =
    (c * t) * (1 - (1 - d) * (1 - d)) / (d ^ 2 * d ^ 2) by ring, hct]
  field_simp
  ring

/-! ### Ultrametric bookkeeping -/

omit [CompleteSpace K] in
theorem norm_sub_eq_left_of_lt {a b : K} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'),
    norm_neg, max_eq_left h.le]

omit [CompleteSpace K] in
theorem norm_one_sub_of_lt {x : K} (h : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  rw [norm_sub_eq_left_of_lt (by simpa using h), norm_one]

omit [CompleteSpace K] in
theorem norm_one_sub_of_gt {x : K} (h : 1 < ‖x‖) : ‖1 - x‖ = ‖x‖ := by
  rw [← norm_neg, neg_sub, norm_sub_eq_left_of_lt (by simpa using h)]

omit [CompleteSpace K] in
theorem le_norm_one_sub_of_ne {x : K} (h : ‖x‖ ≠ 1) : ‖x‖ ≤ ‖1 - x‖ := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [norm_one_sub_of_lt h]; exact h.le
  · rw [norm_one_sub_of_gt h]

omit [CompleteSpace K] in
/-- An explicit radius: on `‖s - t‖ < r` nothing changes in the norms of the denominators. -/
theorem exists_radius (q t : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht0 : t ≠ 0)
    (ht : ∀ m : ℤ, q ^ m * t ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ‖t‖ ∧ ∀ m : ℤ, r * ‖q‖ ^ m ≤ ‖1 - q ^ m * t‖ := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have generic : ∀ m : ℤ, ‖q ^ m * t‖ ≠ 1 → ‖t‖ * ‖q‖ ^ m ≤ ‖1 - q ^ m * t‖ := by
    intro m hm
    have := le_norm_one_sub_of_ne hm
    rw [norm_mul, norm_zpow] at this
    linarith [mul_comm ‖t‖ (‖q‖ ^ m)]
  by_cases hex : ∃ m₀ : ℤ, ‖q ^ m₀ * t‖ = 1
  · obtain ⟨m₀, hm₀⟩ := hex
    have hd : 0 < ‖1 - q ^ m₀ * t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ht m₀).symm)
    have hqm : 0 < ‖q‖ ^ m₀ := zpow_pos hqpos m₀
    refine ⟨min ‖t‖ (‖1 - q ^ m₀ * t‖ / ‖q‖ ^ m₀), lt_min htpos (div_pos hd hqm),
      min_le_left _ _, fun m => ?_⟩
    by_cases hmm : m = m₀
    · subst hmm
      calc min ‖t‖ (‖1 - q ^ m * t‖ / ‖q‖ ^ m) * ‖q‖ ^ m
          ≤ (‖1 - q ^ m * t‖ / ‖q‖ ^ m) * ‖q‖ ^ m :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hqm.le
        _ = ‖1 - q ^ m * t‖ := div_mul_cancel₀ _ hqm.ne'
    · have hne : ‖q ^ m * t‖ ≠ 1 := by
        intro h
        apply hmm
        have h1 : ‖q‖ ^ m * ‖t‖ = ‖q‖ ^ m₀ * ‖t‖ := by
          rw [← norm_zpow, ← norm_zpow, ← norm_mul, ← norm_mul, h, hm₀]
        exact zpow_right_injective₀ hqpos hq.ne (mul_right_cancel₀ htpos.ne' h1)
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (zpow_pos hqpos m).le).trans
        (generic m hne)
  · push_neg at hex
    exact ⟨‖t‖, htpos, le_rfl, fun m => generic m (hex m)⟩

omit [CompleteSpace K] in
theorem norm_eq_on_ball {q t s : K} {r : ℝ} (hrt : r ≤ ‖t‖)
    (hr : ∀ m : ℤ, r * ‖q‖ ^ m ≤ ‖1 - q ^ m * t‖) (hs : ‖s - t‖ < r) :
    ‖s‖ = ‖t‖ ∧ ∀ m : ℤ, ‖1 - q ^ m * s‖ = ‖1 - q ^ m * t‖ := by
  refine ⟨?_, fun m => ?_⟩
  · have : s = t - (t - s) := by ring
    rw [this, norm_sub_eq_left_of_lt (by rw [norm_sub_rev]; linarith)]
  · by_cases hq : q = 0
    · subst hq
      rcases eq_or_ne m 0 with rfl | hm
      · have h0 := hr 0
        simp only [zpow_zero, mul_one, one_mul] at h0
        have hlt : ‖s - t‖ < ‖1 - t‖ := lt_of_lt_of_le hs h0
        simp only [zpow_zero, one_mul]
        have : 1 - s = (1 - t) - (s - t) := by ring
        rw [this, norm_sub_eq_left_of_lt hlt]
      · simp [zero_zpow m hm]
    · have hpos : 0 < ‖q‖ ^ m := zpow_pos (norm_pos_iff.mpr hq) m
      have hlt : ‖q ^ m * (s - t)‖ < ‖1 - q ^ m * t‖ := by
        rw [norm_mul, norm_zpow]
        calc ‖q‖ ^ m * ‖s - t‖ < ‖q‖ ^ m * r := mul_lt_mul_of_pos_left hs hpos
          _ = r * ‖q‖ ^ m := mul_comm _ _
          _ ≤ _ := hr m
      have : 1 - q ^ m * s = (1 - q ^ m * t) - q ^ m * (s - t) := by ring
      rw [this, norm_sub_eq_left_of_lt hlt]

/-! ### Summable majorants over `ℤ` -/

theorem summable_int_of_eventually_geom {g : ℤ → ℝ} {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hpos : ∀ᶠ n : ℕ in atTop, ‖g n‖ ≤ C * ρ ^ n)
    (hneg : ∀ᶠ n : ℕ in atTop, ‖g (-n)‖ ≤ C * ρ ^ n) : Summable g := by
  have hgeo : Summable (fun n : ℕ => C * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ).mul_left C
  exact Summable.of_nat_of_neg (Summable.of_norm_bounded_eventually_nat hgeo hpos)
    (Summable.of_norm_bounded_eventually_nat hgeo hneg)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem eventually_small (q t : K) (hq : ‖q‖ < 1) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ‖q‖ ^ n * ‖t‖ < c ∧ ‖q‖ ^ n < c * ‖t‖ ∨ t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact Eventually.of_forall fun _ => Or.inr rfl
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have h0 : Tendsto (fun n : ℕ => ‖q‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq
  have e1 := h0.eventually (gt_mem_nhds (show (0 : ℝ) < c / ‖t‖ from div_pos hc htpos))
  have e2 := h0.eventually (gt_mem_nhds (show (0 : ℝ) < c * ‖t‖ from mul_pos hc htpos))
  filter_upwards [e1, e2] with n h1 h2
  left
  exact ⟨by rwa [lt_div_iff₀ htpos] at h1, h2⟩

/-- Majorant for `xTerm`. -/
noncomputable def Bx (q t : K) (m : ℤ) : ℝ := ‖q ^ m * t‖ / ‖1 - q ^ m * t‖ ^ 2

/-- Majorant for `slopeTerm`. -/
noncomputable def Bs (q t : K) (m : ℤ) : ℝ :=
  ‖q‖ ^ m * max 1 (‖q ^ m * t‖ ^ 2) / ‖1 - q ^ m * t‖ ^ 4

omit [CompleteSpace K] in
theorem summable_Bx_Bs (q t : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht0 : t ≠ 0) :
    Summable (Bx q t) ∧ Summable (Bs q t) := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have ev := eventually_small q t hq 1 one_pos
  have pos_n : ∀ n : ℕ, ‖q‖ ^ n * ‖t‖ < 1 →
      ‖q ^ (n : ℤ) * t‖ = ‖q‖ ^ n * ‖t‖ ∧ ‖1 - q ^ (n : ℤ) * t‖ = 1 := by
    intro n hn
    have e : ‖q ^ (n : ℤ) * t‖ = ‖q‖ ^ n * ‖t‖ := by
      rw [norm_mul, zpow_natCast, norm_pow]
    exact ⟨e, norm_one_sub_of_lt (e ▸ hn)⟩
  have neg_n : ∀ n : ℕ, ‖q‖ ^ n < 1 * ‖t‖ →
      ‖q ^ (-(n : ℤ)) * t‖ = ‖t‖ / ‖q‖ ^ n ∧
        ‖1 - q ^ (-(n : ℤ)) * t‖ = ‖t‖ / ‖q‖ ^ n := by
    intro n hn
    have e : ‖q ^ (-(n : ℤ)) * t‖ = ‖t‖ / ‖q‖ ^ n := by
      rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow, inv_mul_eq_div]
    have hgt : 1 < ‖q ^ (-(n : ℤ)) * t‖ := by
      rw [e, one_lt_div (pow_pos hqpos n)]; linarith
    exact ⟨e, (norm_one_sub_of_gt hgt).trans e⟩
  constructor
  · refine summable_int_of_eventually_geom (C := max ‖t‖ (1 / ‖t‖)) (norm_nonneg q) hq ?_ ?_
    · filter_upwards [ev] with n hn
      rcases hn with ⟨h1, -⟩ | h
      · obtain ⟨e1, e2⟩ := pos_n n h1
        unfold Bx
        rw [e1, e2, one_pow, div_one, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · exact absurd h ht0
    · filter_upwards [ev] with n hn
      rcases hn with ⟨-, h2⟩ | h
      · obtain ⟨e1, e2⟩ := neg_n n h2
        unfold Bx
        rw [e1, e2, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hp : 0 < ‖q‖ ^ n := pow_pos hqpos n
        calc ‖t‖ / ‖q‖ ^ n / (‖t‖ / ‖q‖ ^ n) ^ 2 = 1 / ‖t‖ * ‖q‖ ^ n := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      · exact absurd h ht0
  · refine summable_int_of_eventually_geom (C := max 1 (1 / ‖t‖ ^ 2)) (norm_nonneg q) hq ?_ ?_
    · filter_upwards [ev] with n hn
      rcases hn with ⟨h1, -⟩ | h
      · obtain ⟨e1, e2⟩ := pos_n n h1
        unfold Bs
        have hsq : (‖q‖ ^ n * ‖t‖) ^ 2 ≤ 1 := by
          have := mul_nonneg (pow_nonneg (norm_nonneg q) n) (norm_nonneg t)
          nlinarith
        rw [e1, e2, max_eq_left hsq, one_pow, div_one, mul_one, zpow_natCast,
          Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
        exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
      · exact absurd h ht0
    · filter_upwards [ev] with n hn
      rcases hn with ⟨-, h2⟩ | h
      · obtain ⟨e1, e2⟩ := neg_n n h2
        unfold Bs
        have hp : 0 < ‖q‖ ^ n := pow_pos hqpos n
        have hgt : 1 ≤ (‖t‖ / ‖q‖ ^ n) ^ 2 := by
          have : 1 < ‖t‖ / ‖q‖ ^ n := by rw [one_lt_div hp]; linarith
          nlinarith
        rw [e1, e2, max_eq_right hgt, zpow_neg, zpow_natCast,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc (‖q‖ ^ n)⁻¹ * (‖t‖ / ‖q‖ ^ n) ^ 2 / (‖t‖ / ‖q‖ ^ n) ^ 4
            = 1 / ‖t‖ ^ 2 * ‖q‖ ^ n := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      · exact absurd h ht0

/-! ### The derivative `t X_q'(t) = 2 Y_q(t) + X_q(t)` -/

/-- **Genuine nonarchimedean derivative of the Tate coordinate.**  For `0 < ‖q‖ < 1`, `t ≠ 0` and
`t ∉ q^ℤ`, `X_q` is differentiable at `t` with derivative the (convergent) slope series at `s = t`. -/
theorem hasDerivAt_Xq_tsum (q t : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht0 : t ≠ 0)
    (ht : ∀ m : ℤ, q ^ m * t ≠ 1) :
    HasDerivAt (Xq q) (∑' m : ℤ, slopeTerm q t t m) t := by
  obtain ⟨r, hr0, hrt, hr⟩ := exists_radius q t hq0 hq ht0 ht
  obtain ⟨sBx, sBs⟩ := summable_Bx_Bs q t hq0 hq ht0
  have hden : ∀ m : ℤ, 1 - q ^ m * t ≠ 0 := fun m => sub_ne_zero.mpr (ht m).symm
  set U := Metric.ball t r with hU
  have hball : ∀ s ∈ U, ‖s‖ = ‖t‖ ∧ ∀ m : ℤ, ‖1 - q ^ m * s‖ = ‖1 - q ^ m * t‖ := by
    intro s hs
    rw [hU, Metric.mem_ball, dist_eq_norm] at hs
    exact norm_eq_on_ball hrt hr hs
  have hdens : ∀ s ∈ U, ∀ m : ℤ, 1 - q ^ m * s ≠ 0 := by
    intro s hs m h
    have := (hball s hs).2 m
    rw [h, norm_zero] at this
    exact hden m (norm_eq_zero.mp this.symm)
  have hxsum : ∀ s ∈ U, Summable (xTerm q s) := by
    intro s hs
    refine Summable.of_norm_bounded sBx (fun m => le_of_eq ?_)
    unfold xTerm Bx
    rw [norm_div, norm_pow, norm_mul, norm_mul, (hball s hs).1, (hball s hs).2 m]
  have hsbound : ∀ s ∈ U, ∀ m : ℤ, ‖slopeTerm q s t m‖ ≤ Bs q t m := by
    intro s hs m
    unfold slopeTerm Bs
    have hnum : ‖1 - q ^ m * s * (q ^ m * t)‖ ≤ max 1 (‖q ^ m * t‖ ^ 2) := by
      refine (norm_sub_le_max_ultra _ _).trans ?_
      have e : ‖q ^ m * s‖ = ‖q ^ m * t‖ := by rw [norm_mul, norm_mul, (hball s hs).1]
      rw [norm_one, norm_mul (q ^ m * s), e, sq]
    rw [norm_div, norm_mul (q ^ m), norm_mul ((1 - q ^ m * s) ^ 2), norm_pow, norm_pow,
      (hball s hs).2 m, norm_zpow, ← pow_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (zpow_nonneg (norm_nonneg _) _)) (by positivity)
  have hcont : ContinuousOn (fun s => ∑' m : ℤ, slopeTerm q s t m) U := by
    refine continuousOn_tsum (fun m => ?_) sBs (fun m s hs => hsbound s hs m)
    unfold slopeTerm
    exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      (fun s hs => mul_ne_zero (pow_ne_zero _ (hdens s hs m)) (pow_ne_zero _ (hden m)))
  have hcontAt : ContinuousAt (fun s => ∑' m : ℤ, slopeTerm q s t m) t :=
    hcont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : (fun s => ∑' m : ℤ, slopeTerm q s t m) =ᶠ[𝓝[≠] t] slope (Xq q) t := by
    have hmem : U ∈ 𝓝[≠] t :=
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
    filter_upwards [hmem, self_mem_nhdsWithin] with s hs hst
    have hst' : s - t ≠ 0 := sub_ne_zero.mpr hst
    rw [slope_def_field]
    unfold Xq
    rw [show (∑' m, xTerm q s m) - 2 * s1 q - ((∑' m, xTerm q t m) - 2 * s1 q) =
        (∑' m, xTerm q s m) - ∑' m, xTerm q t m by ring,
      ← (hxsum s hs).tsum_sub (hxsum t (Metric.mem_ball_self hr0))]
    rw [tsum_congr (fun m => xTerm_sub q s t m (hdens s hs m) (hden m)), tsum_mul_left]
    field_simp
  exact (hcontAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq

theorem mul_tsum_slopeTerm_diag (q t : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht0 : t ≠ 0)
    (ht : ∀ m : ℤ, q ^ m * t ≠ 1) :
    t * ∑' m : ℤ, slopeTerm q t t m = 2 * Yq q t + Xq q t := by
  obtain ⟨sBx, sBs⟩ := summable_Bx_Bs q t hq0 hq ht0
  have hden : ∀ m : ℤ, 1 - q ^ m * t ≠ 0 := fun m => sub_ne_zero.mpr (ht m).symm
  have hS : Summable (slopeTerm q t t) := by
    refine Summable.of_norm_bounded sBs (fun m => ?_)
    unfold slopeTerm Bs
    have hnum : ‖1 - q ^ m * t * (q ^ m * t)‖ ≤ max 1 (‖q ^ m * t‖ ^ 2) := by
      refine (norm_sub_le_max_ultra _ _).trans ?_
      rw [norm_one, norm_mul (q ^ m * t), sq]
    rw [norm_div, norm_mul (q ^ m), norm_mul ((1 - q ^ m * t) ^ 2), norm_pow, norm_zpow,
      ← pow_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (zpow_nonneg (norm_nonneg _) _)) (by positivity)
  have hX : Summable (xTerm q t) := by
    refine Summable.of_norm_bounded sBx (fun m => le_of_eq ?_)
    unfold xTerm Bx
    rw [norm_div, norm_pow]
  have hY2 : Summable (fun m => 2 * yTerm q t m) := by
    have := (hS.mul_left t).sub hX
    refine this.congr (fun m => ?_)
    rw [slopeTerm_diag q t m (hden m)]
    ring
  rw [← tsum_mul_left, tsum_congr (fun m => slopeTerm_diag q t m (hden m)),
    hY2.tsum_add hX, tsum_mul_left]
  unfold Yq Xq
  ring

/-- **`t · X_q'(t) = 2 Y_q(t) + X_q(t)`** as a `HasDerivAt` statement. -/
theorem hasDerivAt_Xq (q t : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht0 : t ≠ 0)
    (ht : ∀ m : ℤ, q ^ m * t ≠ 1) :
    HasDerivAt (Xq q) ((2 * Yq q t + Xq q t) / t) t := by
  have h := hasDerivAt_Xq_tsum q t hq0 hq ht0 ht
  rwa [← mul_tsum_slopeTerm_diag q t hq0 hq ht0 ht, mul_div_cancel_left₀ _ ht0]

theorem mul_deriv_Xq (q t : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht0 : t ≠ 0)
    (ht : ∀ m : ℤ, q ^ m * t ≠ 1) :
    t * deriv (Xq q) t = 2 * Yq q t + Xq q t := by
  rw [(hasDerivAt_Xq q t hq0 hq ht0 ht).deriv, mul_div_cancel₀ _ ht0]

/-! ### Continuity of `θ_q` and the diagonal limit -/

/-- `θ_q` is continuous at every `z ≠ 0` (ultrametric: on `‖w - z‖ < ‖z‖` all term norms are
those at `z`). -/
theorem continuousAt_theta (q z : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    ContinuousAt (theta q) z := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set U := Metric.ball z ‖z‖
  have hnorm : ∀ w ∈ U, ‖w‖ = ‖z‖ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have : w = z - (z - w) := by ring
    rw [this, norm_sub_eq_left_of_lt (by rw [norm_sub_rev]; exact hw)]
  have hne : ∀ w ∈ U, w ≠ 0 := fun w hw h => by
    have := hnorm w hw; rw [h, norm_zero] at this; exact hzpos.ne this
  have hcont : ContinuousOn (fun w => ∑' n : ℤ, q ^ tri n * w ^ n) U := by
    refine continuousOn_tsum (u := fun n => ‖q ^ tri n * z ^ n‖) (fun n => ?_)
      (summable_norm_theta_terms q z hq0 hq hz) (fun n w hw => le_of_eq ?_)
    · exact continuousOn_const.mul (continuousOn_id.zpow₀ n (fun w hw => Or.inl (hne w hw)))
    · rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, hnorm w hw]
  have := hcont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hzpos))
  exact this

/-- The supplied difference lemma (user-provided, locally verified elsewhere; **not** a
multiplication theorem), stated exactly in its multiplied form, with `u v ∉ q^ℤ`. -/
def DifferenceLemma (q : K) : Prop :=
  ∀ u v : K, u ≠ 0 → v ≠ 0 → (∀ m : ℤ, q ^ m * u ≠ 1) → (∀ m : ℤ, q ^ m * v ≠ 1) →
    v * (Xq q v - Xq q u) * theta q (-u) ^ 2 * theta q (-v) ^ 2 =
      euler q ^ 6 * theta q (-(u * v)) * theta q (-(u / v))

theorem Dmul_one_zero' (q : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : Dmul q 1 = 0 := by
  rw [D_eq_sigma q 1 hq0 hq one_ne_zero]; ring

/-- **Multiplied `ψ₂`/`D` identity by the diagonal limit.**  For `t ≠ 0`, `t ∉ q^ℤ`:
`(2 Y_q(t) + X_q(t)) · D_q(t)⁴ = - C_q⁹ · t · D_q(t²)`.  Both sides may vanish (e.g. `t = -1`). -/
theorem psi2_D_identity (q u : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hDiff : DifferenceLemma q)
    (hu0 : u ≠ 0) (hu : ∀ m : ℤ, q ^ m * u ≠ 1) :
    (2 * Yq q u + Xq q u) * Dmul q u ^ 4 = -euler q ^ 9 * u * Dmul q (u ^ 2) := by
  obtain ⟨r, hr0, hru, hr⟩ := exists_radius q u hq0 hq hu0 hu
  have hden : ∀ m : ℤ, 1 - q ^ m * u ≠ 0 := fun m => sub_ne_zero.mpr (hu m).symm
  -- the two sides of the difference lemma divided by `v - u`
  set F : K → K := fun v => slope (Xq q) u v * v * theta q (-u) ^ 2 * theta q (-v) ^ 2
  set G : K → K := fun v => -(euler q ^ 6 * theta q (-(u * v)) * slope (Dmul q) 1 (u / v) / u)
  have hmem : Metric.ball u r ∈ 𝓝[≠] u :=
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
  have hFG : F =ᶠ[𝓝[≠] u] G := by
    filter_upwards [hmem, self_mem_nhdsWithin] with v hv hvu
    rw [Metric.mem_ball, dist_eq_norm] at hv
    obtain ⟨hvn, hvd⟩ := norm_eq_on_ball hru hr hv
    have hv0 : v ≠ 0 := fun h => by
      rw [h, norm_zero] at hvn; exact hu0 (norm_eq_zero.mp hvn.symm)
    have hvq : ∀ m : ℤ, q ^ m * v ≠ 1 := fun m h => by
      have := hvd m; rw [h, sub_self, norm_zero] at this
      exact hden m (norm_eq_zero.mp this.symm)
    have hvu' : v - u ≠ 0 := sub_ne_zero.mpr hvu
    have key := hDiff u v hu0 hv0 hu hvq
    have hD : theta q (-(u / v)) = Dmul q (u / v) * (v / u) := by
      unfold Dmul; field_simp
    have hslope : Dmul q (u / v) = (u / v - 1) * slope (Dmul q) 1 (u / v) := by
      rw [slope_def_field, Dmul_one_zero' q hq0 hq, sub_zero]
      have : u / v - 1 ≠ 0 := by
        rw [sub_ne_zero, Ne, div_eq_one_iff_eq hv0]; exact fun h => hvu h.symm
      have huv : u - v ≠ 0 := sub_ne_zero.mpr (fun h => hvu h.symm)
      field_simp
    simp only [F, G]
    rw [slope_def_field]
    rw [hD, hslope] at key
    rw [show (Xq q v - Xq q u) / (v - u) * v * theta q (-u) ^ 2 * theta q (-v) ^ 2 =
      (v * (Xq q v - Xq q u) * theta q (-u) ^ 2 * theta q (-v) ^ 2) / (v - u) by ring, key]
    field_simp
    ring
  -- limit of `F`
  have hthv : Tendsto (fun v => theta q (-v)) (𝓝[≠] u) (𝓝 (theta q (-u))) := by
    have := (continuousAt_theta q (-u) hq0 hq (neg_ne_zero.mpr hu0)).tendsto.comp
      ((continuous_neg (G := K)).tendsto u)
    exact this.mono_left nhdsWithin_le_nhds
  have hslopeX : Tendsto (slope (Xq q) u) (𝓝[≠] u) (𝓝 ((2 * Yq q u + Xq q u) / u)) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_Xq q u hq0 hq hu0 hu)
  have hid : Tendsto (fun v : K => v) (𝓝[≠] u) (𝓝 u) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto u)
  have hF : Tendsto F (𝓝[≠] u)
      (𝓝 ((2 * Yq q u + Xq q u) / u * u * theta q (-u) ^ 2 * theta q (-u) ^ 2)) :=
    ((hslopeX.mul hid).mul tendsto_const_nhds).mul (hthv.pow 2)
  -- limit of `G`
  have hdiv : Tendsto (fun v => u / v) (𝓝[≠] u) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun v => u / v) (𝓝 u) (𝓝 (u / u)) :=
        (continuousAt_const.div continuousAt_id hu0).tendsto
      rw [div_self hu0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      intro h
      apply hv
      by_cases hv0 : v = 0
      · simp [hv0] at h
      · exact ((div_eq_one_iff_eq hv0).mp h).symm
  have hslopeD : Tendsto (fun v => slope (Dmul q) 1 (u / v)) (𝓝[≠] u) (𝓝 (euler q ^ 3)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_D_one q hq0 hq)).comp hdiv
  have hthuv : Tendsto (fun v => theta q (-(u * v))) (𝓝[≠] u) (𝓝 (theta q (-(u * u)))) := by
    have hc : Continuous (fun v : K => -(u * v)) := by fun_prop
    have := (continuousAt_theta q (-(u * u)) hq0 hq (by simp [hu0])).tendsto.comp (hc.tendsto u)
    exact this.mono_left nhdsWithin_le_nhds
  have hG : Tendsto G (𝓝[≠] u)
      (𝓝 (-(euler q ^ 6 * theta q (-(u * u)) * euler q ^ 3 / u))) :=
    (((tendsto_const_nhds.mul hthuv).mul hslopeD).div_const u).neg
  have heq := tendsto_nhds_unique (hF.congr' hFG) hG
  rw [show u * u = u ^ 2 by ring] at heq
  -- clear denominators
  unfold Dmul
  have h4 : (2 * Yq q u + Xq q u) * theta q (-u) ^ 4 * u = -(euler q ^ 9 * theta q (-u ^ 2)) := by
    have := congrArg (· * u) heq
    field_simp at this
    linear_combination this
  linear_combination u ^ 3 * h4

/-! ### Consequences in the odd theta `H_q(u) = u θ_q(-u²)` -/

/-- The `ψ₂` identity in the `H`-normalization, `t = u²`:
`C_q⁹ H_q(u²) = -(2 Y_q(u²) + X_q(u²)) H_q(u)⁴` for `u² ∉ q^ℤ` (multiplied; both sides vanish when
`u² ∈ -q^ℤ`).  This is the `n = 2` analogue of the odd multiplication formula, with sign `-1`. -/
theorem psi2_H_identity (q u : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hDiff : DifferenceLemma q)
    (hu0 : u ≠ 0) (hu : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1) :
    euler q ^ 9 * thetaOdd q (u ^ 2) =
      -(2 * Yq q (u ^ 2) + Xq q (u ^ 2)) * thetaOdd q u ^ 4 := by
  have h := psi2_D_identity q (u ^ 2) hq0 hq hDiff (pow_ne_zero 2 hu0) hu
  unfold Dmul at h
  unfold thetaOdd
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu0
  apply mul_left_cancel₀ hu4
  linear_combination h

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The supplied difference lemma rewritten in `H`: for `a, b ≠ 0`, `a², b² ∉ q^ℤ`,
`(X_q(b²) - X_q(a²)) H_q(a)² H_q(b)² = C_q⁶ H_q(ab) H_q(a/b)`. -/
theorem diff_H (q a b : K) (hDiff : DifferenceLemma q) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ∀ m : ℤ, q ^ m * a ^ 2 ≠ 1) (hb : ∀ m : ℤ, q ^ m * b ^ 2 ≠ 1) :
    (Xq q (b ^ 2) - Xq q (a ^ 2)) * thetaOdd q a ^ 2 * thetaOdd q b ^ 2 =
      euler q ^ 6 * thetaOdd q (a * b) * thetaOdd q (a / b) := by
  have h := hDiff (a ^ 2) (b ^ 2) (pow_ne_zero 2 ha0) (pow_ne_zero 2 hb0) ha hb
  unfold thetaOdd
  rw [show -(a * b) ^ 2 = -(a ^ 2 * b ^ 2) by ring, show -(a / b) ^ 2 = -(a ^ 2 / b ^ 2) by ring]
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
  apply mul_left_cancel₀ hb2
  rw [show b ^ 2 * ((Xq q (b ^ 2) - Xq q (a ^ 2)) * (a * theta q (-a ^ 2)) ^ 2 *
      (b * theta q (-b ^ 2)) ^ 2) = a ^ 2 * b ^ 2 *
      (b ^ 2 * (Xq q (b ^ 2) - Xq q (a ^ 2)) * theta q (-a ^ 2) ^ 2 * theta q (-b ^ 2) ^ 2) by ring,
    h]
  field_simp

/-- **Weierstrass three-term relation for the odd theta**, derived only from the supplied
difference lemma and `C_q ≠ 0`: for `a, b, c ≠ 0` with `a², b², c² ∉ q^ℤ`,
`H(ab)H(a/b)H(c)² + H(bc)H(b/c)H(a)² + H(ca)H(c/a)H(b)² = 0`.  With `a = u^m, b = u^n, c = u^r`
this is the elliptic-net relation for `H_k = H_q(u^k)`; no division by `ψ₂` occurs. -/
theorem three_term_H (q a b c : K) (hq : ‖q‖ < 1) (hDiff : DifferenceLemma q)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (ha : ∀ m : ℤ, q ^ m * a ^ 2 ≠ 1) (hb : ∀ m : ℤ, q ^ m * b ^ 2 ≠ 1)
    (hc : ∀ m : ℤ, q ^ m * c ^ 2 ≠ 1) :
    thetaOdd q (a * b) * thetaOdd q (a / b) * thetaOdd q c ^ 2 +
      thetaOdd q (b * c) * thetaOdd q (b / c) * thetaOdd q a ^ 2 +
      thetaOdd q (c * a) * thetaOdd q (c / a) * thetaOdd q b ^ 2 = 0 := by
  have h1 := diff_H q a b hDiff ha0 hb0 ha hb
  have h2 := diff_H q b c hDiff hb0 hc0 hb hc
  have h3 := diff_H q c a hDiff hc0 ha0 hc ha
  have hC : euler q ^ 6 ≠ 0 := pow_ne_zero 6 (euler_ne_zero q hq)
  apply mul_left_cancel₀ hC
  linear_combination (-(thetaOdd q c ^ 2)) * h1 - thetaOdd q a ^ 2 * h2 - thetaOdd q b ^ 2 * h3

/-- The odd theta is odd: `H_q(u⁻¹) = -H_q(u)`. -/
theorem thetaOdd_inv (q u : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hu0 : u ≠ 0) :
    thetaOdd q u⁻¹ = -thetaOdd q u := by
  rw [H_eq_sigma q u⁻¹ hq0 hq (inv_ne_zero hu0), H_eq_sigma q u hq0 hq hu0]
  unfold sigmaProd
  rw [show (u⁻¹) ^ 2 = (u ^ 2)⁻¹ by rw [inv_pow]]
  simp only [inv_inv]
  rw [show (fun m : ℕ => (1 - q ^ (m + 1) * (u ^ 2)⁻¹) * (1 - q ^ (m + 1) * u ^ 2)) =
    fun m : ℕ => (1 - q ^ (m + 1) * u ^ 2) * (1 - q ^ (m + 1) * (u ^ 2)⁻¹) by
      funext m; ring]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- `n = 1` case of the odd multiplication formula (trivially `ψ₁ = 1`). -/
theorem multiplication_n_one (q u : K) :
    euler q ^ (3 * (1 ^ 2 - 1)) * thetaOdd q (u ^ 1) = 1 * thetaOdd q u ^ (1 ^ 2) := by
  simp

/-- `H_q(u) ≠ 0` for `u² ∉ q^ℤ` (zero set of `θ_q`, reused from `ThetaDuplication`). -/
theorem thetaOdd_ne_zero (q u : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hu0 : u ≠ 0)
    (hu : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1) : thetaOdd q u ≠ 0 := by
  unfold thetaOdd
  refine mul_ne_zero hu0 (fun h => ?_)
  obtain ⟨k, hk⟩ := (GateAKernels.ThetaDuplication.theta_eq_zero_iff q (-u ^ 2) hq0 hq
    (neg_ne_zero.mpr (pow_ne_zero 2 hu0))).mp h
  apply hu (-k)
  rw [neg_inj] at hk
  rw [hk, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero k hq0)]

/-- **The `n = 3` initial term from the difference lemma**:
`C_q^24 H_q(u³) = ψ₂(P)² (X_q(u²) - X_q(u⁴)) H_q(u)⁹` for `u², u⁴ ∉ q^ℤ`, i.e.
`W_3 = ψ₂² (x(P) - X_q(u⁴))`.  Identifying `X_q(u⁴)` with `x(2P)` (duplication on the standard
model) is the remaining open input for `W_3 = ψ_3(P)`. -/
theorem W3_formula (q u : K) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hDiff : DifferenceLemma q)
    (hu0 : u ≠ 0) (hu2 : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1) (hu4 : ∀ m : ℤ, q ^ m * (u ^ 2) ^ 2 ≠ 1) :
    euler q ^ 24 * thetaOdd q (u ^ 3) =
      (2 * Yq q (u ^ 2) + Xq q (u ^ 2)) ^ 2 * (Xq q (u ^ 2) - Xq q (u ^ 4)) *
        thetaOdd q u ^ 9 := by
  have h1 := diff_H q (u ^ 2) u hDiff (pow_ne_zero 2 hu0) hu0 hu4 hu2
  rw [show u ^ 2 * u = u ^ 3 by ring, show u ^ 2 / u = u by field_simp,
    show (u ^ 2) ^ 2 = u ^ 4 by ring] at h1
  have h2 := psi2_H_identity q u hq0 hq hDiff hu0 hu2
  have hH := thetaOdd_ne_zero q u hq0 hq hu0 hu2
  apply mul_right_cancel₀ hH
  linear_combination (-(euler q) ^ 18) * h1 +
    ((Xq q (u ^ 2) - Xq q (u ^ 4)) * thetaOdd q u ^ 2 *
      (euler q ^ 9 * thetaOdd q (u ^ 2) - (2 * Yq q (u ^ 2) + Xq q (u ^ 2)) * thetaOdd q u ^ 4)) * h2

end GateAKernels.Round2.Division

-- Local pinned4.32 audits.
#print axioms GateAKernels.Round2.Division.xTerm
#print axioms GateAKernels.Round2.Division.yTerm
#print axioms GateAKernels.Round2.Division.s1
#print axioms GateAKernels.Round2.Division.Xq
#print axioms GateAKernels.Round2.Division.Yq
#print axioms GateAKernels.Round2.Division.slopeTerm
#print axioms GateAKernels.Round2.Division.xTerm_sub
#print axioms GateAKernels.Round2.Division.slopeTerm_diag
#print axioms GateAKernels.Round2.Division.norm_sub_eq_left_of_lt
#print axioms GateAKernels.Round2.Division.norm_one_sub_of_lt
#print axioms GateAKernels.Round2.Division.norm_one_sub_of_gt
#print axioms GateAKernels.Round2.Division.le_norm_one_sub_of_ne
#print axioms GateAKernels.Round2.Division.exists_radius
#print axioms GateAKernels.Round2.Division.norm_eq_on_ball
#print axioms GateAKernels.Round2.Division.summable_int_of_eventually_geom
#print axioms GateAKernels.Round2.Division.eventually_small
#print axioms GateAKernels.Round2.Division.Bx
#print axioms GateAKernels.Round2.Division.Bs
#print axioms GateAKernels.Round2.Division.summable_Bx_Bs
#print axioms GateAKernels.Round2.Division.hasDerivAt_Xq_tsum
#print axioms GateAKernels.Round2.Division.mul_tsum_slopeTerm_diag
#print axioms GateAKernels.Round2.Division.hasDerivAt_Xq
#print axioms GateAKernels.Round2.Division.mul_deriv_Xq
#print axioms GateAKernels.Round2.Division.continuousAt_theta
#print axioms GateAKernels.Round2.Division.DifferenceLemma
#print axioms GateAKernels.Round2.Division.Dmul_one_zero'
#print axioms GateAKernels.Round2.Division.psi2_D_identity
#print axioms GateAKernels.Round2.Division.psi2_H_identity
#print axioms GateAKernels.Round2.Division.diff_H
#print axioms GateAKernels.Round2.Division.three_term_H
#print axioms GateAKernels.Round2.Division.thetaOdd_inv
#print axioms GateAKernels.Round2.Division.multiplication_n_one
#print axioms GateAKernels.Round2.Division.thetaOdd_ne_zero
#print axioms GateAKernels.Round2.Division.W3_formula
