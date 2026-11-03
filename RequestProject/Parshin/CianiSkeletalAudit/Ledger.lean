module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiSkeletalAudit
noncomputable section

def metricConstant : ℝ :=
  6*Real.log 8+12*Real.log (2*Real.pi)+6*Real.log (2*Real.pi^4)

/-- The upper half of the stable degree-eight isogeny height estimate. -/
theorem isogeny_height_upper (h : ℝ) (he : Fin 3 → ℝ)
    (hiso : |h-∑ i, he i| ≤ Real.log 8/2) :
    h ≤ (∑ i, he i)+Real.log 8/2 := by
  have := (abs_le.mp hiso).2
  linarith

/-- The exact signed all-parameter bound from explicit geometric/analytic
inputs; no Berkovich, elliptic height, or delta theorem is introduced as an axiom. -/
theorem signed_metric_bound (W h D0 D1 δ : ℝ) (he Δ A : Fin 3 → ℝ)
    (hfinite : ∑ i, Δ i ≤ 2*D0)
    (hiso : h ≤ (∑ i, he i)+Real.log 8/2)
    (hell : ∀ i, 12*he i = Δ i+A i)
    (hNoether : 12*h = W+D0+D1+δ-12*Real.log (2*Real.pi))
    (hδ : -6*Real.log (2*Real.pi^4) ≤ δ) :
    W ≤ D0-D1+(∑ i, A i)+metricConstant := by
  have heq : 12*(∑ i, he i) = (∑ i, Δ i)+(∑ i, A i) := by
    rw [Finset.mul_sum]
    simp_rw [hell]
    rw [Finset.sum_add_distrib]
  unfold metricConstant
  linarith

/-- Uniformity follows when the actual three modular costs are uniformly bounded.
The integral lattice sandwich is not charged a second time. -/
theorem uniform_metric_bound (W D0 D1 C M : ℝ) (A : Fin 3 → ℝ)
    (hW : W ≤ D0-D1+(∑ i, A i)+C) (hA : ∀ i, A i ≤ M) :
    W ≤ D0-D1+(3*M+C) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hA i)
  norm_num at hs
  linarith

theorem explicit_modular_remainder (W D0 D1 C Cmod : ℝ) (A j : Fin 3 → ℝ)
    (hW : W ≤ D0-D1+(∑ i, A i)+C)
    (hmod : ∀ i, A i ≤ Real.log (1+|j i|)+Cmod) :
    W ≤ D0-D1+(∑ i, Real.log (1+|j i|))+(3*Cmod+C) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmod i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num at hs
  linarith

theorem two_equal_quotients (j0 j1 : ℝ) :
    (∑ i : Fin 3, Real.log (1+|(![j0,j1,j1]) i|)) =
      Real.log (1+|j0|)+2*Real.log (1+|j1|) := by
  simp [Fin.sum_univ_succ]; ring

/-- Converts the exact cancellation ledger to the tangential cost bound.
Actual stable-discriminant identification with the rational j-denominator
must be supplied separately. -/
theorem tangential_cost (logD Δ0 D0 c : ℝ)
    (hc : c ≤ 16) (hcancel : 2*logD = Δ0+c*Real.log 2)
    (hfinite : Δ0 ≤ 2*D0) : logD ≤ D0+8*Real.log 2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hc hlog]
end
end ArithCoh.Parshin.CianiSkeletalAudit
