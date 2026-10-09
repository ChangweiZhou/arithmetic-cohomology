import RequestProject.Parshin.IterationTwentyFour.CotreePacket

/-! Uniform positive-packet logarithmic bounds, including the exact
coordinate-unit bound r C/(m-C), proved by termwise monotonicity. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyFour
variable {E : Type*} [DecidableEq E]

theorem log_packet_sandwich {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (r : ℕ) (hr : ∀ S ∈ bases, S.card = r) {l k : E → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : ∀ e, 0 < l e)
    (hlo : ∀ e, a*l e ≤ k e) (hhi : ∀ e, k e ≤ b*l e) :
    (r : ℝ)*Real.log a ≤ Real.log (packet bases k)-Real.log (packet bases l) ∧
    Real.log (packet bases k)-Real.log (packet bases l) ≤ (r : ℝ)*Real.log b := by
  have hk : ∀ e, 0 < k e := fun e => lt_of_lt_of_le (mul_pos ha (hl e)) (hlo e)
  have h := packet_sandwich bases r hr ha.le (fun e => (hl e).le) hlo hhi
  have hlow := Real.log_le_log (mul_pos (pow_pos ha r) (packet_positive hn hl)) h.1
  have hupp := Real.log_le_log (packet_positive hn hk) h.2
  rw [Real.log_mul (pow_ne_zero _ ha.ne') (packet_positive hn hl).ne',
    Real.log_pow] at hlow
  rw [Real.log_mul (pow_ne_zero _ hb.ne') (packet_positive hn hl).ne',
    Real.log_pow] at hupp
  constructor <;> linarith

/-- Sharp rank-Lipschitz bound in logarithmic coordinates. -/
theorem log_packet_lipschitz {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (r : ℕ) (hr : ∀ S ∈ bases, S.card = r) {l k : E → ℝ} {d : ℝ}
    (hl : ∀ e, 0 < l e) (hk : ∀ e, 0 < k e)
    (hd : ∀ e, |Real.log (k e)-Real.log (l e)| ≤ d) :
    |Real.log (packet bases k)-Real.log (packet bases l)| ≤ (r : ℝ)*d := by
  have hlo : ∀ e, Real.exp (-d)*l e ≤ k e := by
    intro e
    have h := (abs_le.mp (hd e)).1
    have he := Real.exp_le_exp.mpr (show -d+Real.log (l e) ≤ Real.log (k e) by linarith)
    simpa [Real.exp_add, Real.exp_log (hl e), Real.exp_log (hk e)] using he
  have hhi : ∀ e, k e ≤ Real.exp d*l e := by
    intro e
    have h := (abs_le.mp (hd e)).2
    have he := Real.exp_le_exp.mpr (show Real.log (k e) ≤ d+Real.log (l e) by linarith)
    simpa [Real.exp_add, Real.exp_log (hl e), Real.exp_log (hk e)] using he
  have h := log_packet_sandwich hn r hr (Real.exp_pos (-d)) (Real.exp_pos d) hl hlo hhi
  simp only [Real.log_exp] at h
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- Plumbing-unit perturbations: only the actual bound on node lengths is
needed. This is uniform over all positive fixed-rank packets. -/
theorem log_packet_unit_perturbation {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (r : ℕ) (hr : ∀ S ∈ bases, S.card = r) {l k : E → ℝ} {m C : ℝ}
    (hC : 0 ≤ C) (hm : C < m) (hl : ∀ e, m ≤ l e)
    (hshift : ∀ e, |k e-l e| ≤ C) :
    |Real.log (packet bases k)-Real.log (packet bases l)| ≤ (r : ℝ)*C/(m-C) := by
  have hmpos : 0 < m := lt_of_le_of_lt hC hm
  have hdpos : 0 < m-C := sub_pos.mpr hm
  have ha : 0 < 1-C/m := by apply sub_pos.mpr; exact (div_lt_one hmpos).mpr hm
  have hb : 0 < 1+C/m := by positivity
  have hp : ∀ e, 0 < l e := fun e => lt_of_lt_of_le hmpos (hl e)
  have hlo : ∀ e, (1-C/m)*l e ≤ k e := by
    intro e
    have hmul : C ≤ (C/m)*l e := by
      have h := mul_le_mul_of_nonneg_left (hl e) (div_nonneg hC hmpos.le)
      have he : (C/m)*m=C := div_mul_cancel₀ _ hmpos.ne'
      rw [he] at h
      exact h
    have h := (abs_le.mp (hshift e)).1
    nlinarith
  have hhi : ∀ e, k e ≤ (1+C/m)*l e := by
    intro e
    have hmul : C ≤ (C/m)*l e := by
      have h := mul_le_mul_of_nonneg_left (hl e) (div_nonneg hC hmpos.le)
      rw [div_mul_cancel₀ _ hmpos.ne'] at h
      exact h
    have h := (abs_le.mp (hshift e)).2
    nlinarith
  have h := log_packet_sandwich hn r hr ha hb hp hlo hhi
  have hup := Real.log_le_sub_one_of_pos hb
  have hlow := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at hlow
  have hrat : (1-C/m)⁻¹-1 = C/(m-C) := by field_simp; ring
  rw [hrat] at hlow
  have hcomp : C/m ≤ C/(m-C) := div_le_div_of_nonneg_left hC hdpos (by linarith)
  have hrpos : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlower := mul_le_mul_of_nonneg_left hlow hrpos
  have hupper := mul_le_mul_of_nonneg_left (show Real.log (1+C/m) ≤ C/(m-C) by linarith) hrpos
  apply abs_le.mpr
  constructor <;> { rw [mul_div_assoc]; nlinarith [h.1, h.2] }

end ArithCoh.Parshin.IterationTwentyFour
