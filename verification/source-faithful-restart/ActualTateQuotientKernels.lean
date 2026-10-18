import ActualTateQuotientMaps

/-! The covering kernel and its actual two-point fibres on Tate analytic
quotients. These statements concern K-points; surjectivity on K-points
is asserted only over an algebraically closed K. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.ActualTateQuotientMaps

open TateCurvesTheta

universe u
variable {K : Type u} [NormedField K] (S Q : TateParameter K) (hsq : S.q ^ 2 = Q.q)

lemma root_zpow_sq (hsq : S.q ^ 2 = Q.q) (n : ℤ) : (S.q ^ n) ^ 2 = Q.q ^ n := by
  calc
    (S.q ^ n) ^ 2 = S.q ^ (n * (2 : ℤ)) := by rw [zpow_mul]; norm_cast
    _ = Q.q ^ n := by rw [mul_comm, root_power S Q hsq]

lemma negative_unit_sq : (-1 : Kˣ) ^ 2 = 1 := by apply Units.ext; simp

def negativeClass (S : TateParameter K) : S.AnalyticQuotient := S.toAnalyticQuotient (-1 : Kˣ)

lemma negative_unit_ne_one (h2 : (2 : K) ≠ 0) : (-1 : Kˣ) ≠ 1 := by
  intro h
  have hv := congrArg (fun a : Kˣ => (a : K)) h
  simp only [Units.val_neg, Units.val_one] at hv
  apply h2
  linear_combination -hv

lemma negativeClass_ne_one (S : TateParameter K) (h2 : (2 : K) ≠ 0) : negativeClass S ≠ 1 := by
  intro h
  have hm : (-1 : Kˣ) ∈ S.qpowers := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hm
  change S.q ^ n = (-1 : Kˣ) at hn
  have heq : S.q ^ (n * 2) = S.q ^ (0 : ℤ) := by
    calc
      S.q ^ (n * (2 : ℤ)) = (S.q ^ n) ^ 2 := by rw [zpow_mul]; norm_cast
      _ = (-1 : Kˣ) ^ 2 := congrArg (fun a : Kˣ => a ^ 2) hn
      _ = S.q ^ (0 : ℤ) := by rw [negative_unit_sq, zpow_zero]
  have hi := S.toTateDatum.q_zpow_injective heq
  have hn0 : n = 0 := by omega
  apply negative_unit_ne_one h2
  simpa only [hn0, zpow_zero] using hn.symm

lemma negativeClass_sq (S : TateParameter K) : negativeClass S ^ 2 = 1 := by
  rw [negativeClass, ← map_pow, negative_unit_sq, map_one]

/-- Exactly the classes of 1 and -1 lie in the covering kernel. -/
lemma covering_eq_one_iff (a : S.AnalyticQuotient) :
    covering S Q hsq a = 1 ↔ a = 1 ∨ a = negativeClass S := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  change covering S Q hsq (S.toAnalyticQuotient a) = 1 ↔
    S.toAnalyticQuotient a = 1 ∨ S.toAnalyticQuotient a = negativeClass S
  rw [covering_mk]
  constructor
  · intro h
    have hm : a ^ 2 ∈ Q.qpowers := (QuotientGroup.eq_one_iff _).mp h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hm
    change Q.q ^ n = a ^ 2 at hn
    have hp : (S.q ^ n) ^ 2 = a ^ 2 := (root_zpow_sq S Q hsq n).trans hn
    have hv : (a : K) ^ 2 = ((S.q ^ n : Kˣ) : K) ^ 2 := by
      simpa only [Units.val_pow_eq_pow_val] using congrArg (fun a : Kˣ => (a : K)) hp.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h | h
    · left
      have ha : a = S.q ^ n := Units.ext h
      rw [ha, map_zpow, S.toAnalyticQuotient_q, one_zpow]
    · right
      have ha : a = (-1 : Kˣ) * S.q ^ n := by apply Units.ext; simpa using h
      rw [ha, map_mul, map_zpow, S.toAnalyticQuotient_q, one_zpow]
      change S.toAnalyticQuotient (-1) * (1 : S.AnalyticQuotient) = S.toAnalyticQuotient (-1)
      exact mul_one (S.toAnalyticQuotient (-1 : Kˣ))
  · rintro (h | h)
    · change covering S Q hsq (S.toAnalyticQuotient a) = 1
      rw [h, map_one]
    · change covering S Q hsq (S.toAnalyticQuotient a) = 1
      rw [h]
      change Q.toAnalyticQuotient ((-1 : Kˣ) ^ 2) = 1
      rw [negative_unit_sq, map_one]

lemma covering_fibre (a b : S.AnalyticQuotient) :
    covering S Q hsq b = covering S Q hsq a ↔ b = a ∨ b = a * negativeClass S := by
  rw [← div_eq_one, ← map_div (covering S Q hsq) b a, covering_eq_one_iff S Q hsq]
  constructor
  · rintro (h | h)
    · exact Or.inl (div_eq_one.mp h)
    · apply Or.inr
      calc
        b = negativeClass S * a := div_eq_iff_eq_mul.mp h
        _ = a * negativeClass S := mul_comm (negativeClass S) a
  · rintro (h | h)
    · left
      rw [h]
      exact div_self' a
    · right
      rw [h]
      exact mul_div_cancel_left a (negativeClass S)

end Iut.SourceFaithful.ActualTateQuotientMaps
