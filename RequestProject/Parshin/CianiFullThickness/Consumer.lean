module
public import RequestProject.Parshin.CianiFullThickness.DenominatorBudgets
public import RequestProject.Parshin.CianiFullThickness.Ledger
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness
open ArithCoh.Parshin.CianiSkeletalAudit
noncomputable section

def selectedJ (m n P Q : ℤ) (i : Fin 3) : ℚ :=
  if i = 0 then rationalJ0 m n else movingJ P Q

/-- The actual reduced rational denominators supply the half-discriminant cost
for the selected three invariants. There is no compactness assumption. -/
theorem selected_log_budget (m n P Q : ℤ)
    (hmn : IsCoprime m n) (hn : 0 < n) (ha : m^2 ≠ 4*n^2)
    (hPQ : IsCoprime P Q) (hP : 0 < P) (hQ : 0 < Q)
    (hQP : Q ≤ 2*P) (hne : P ≠ Q) (i : Fin 3) :
    Real.log (1+|(selectedJ m n P Q i:ℝ)|) ≤
      Real.log ((selectedJ m n P Q i).den:ℝ)/2+Real.log 512001 := by
  unfold selectedJ
  split_ifs
  · simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using
      (fixed_denominator_budget m n hmn hn ha).2
  · simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using
      (moving_denominator_budget P Q hPQ hP hQ hQP hne).2

/-- Full-parameter scalar consequence. Geometric realization of these exact
selected j-invariants, isogeny, skeletal sum, modular bound, Noether identity and
Zhou delta lower bound are explicit inputs, rather than axioms. -/
theorem selected_full_parameter_thickness (m n P Q : ℤ)
    (hmn : IsCoprime m n) (hn : 0 < n) (ha : m^2 ≠ 4*n^2)
    (hPQ : IsCoprime P Q) (hP : 0 < P) (hQ : 0 < Q)
    (hQP : Q ≤ 2*P) (hne : P ≠ Q)
    (W h D0 D1 δ : ℝ) (he A : Fin 3 → ℝ)
    (hiso : h ≤ (∑ i, he i)+Real.log 8/2)
    (hheight : ∀ i, 12*he i = Real.log ((selectedJ m n P Q i).den:ℝ)+A i)
    (hmod : ∀ i, A i ≤ Real.log (1+|(selectedJ m n P Q i:ℝ)|)+14)
    (hfinite : ∑ i, Real.log ((selectedJ m n P Q i).den:ℝ) ≤ 2*D0)
    (hN : 12*h = W+D0+D1+δ-12*Real.log (2*Real.pi))
    (hδ : ArithCoh.Parshin.CompletionCompactType.L3 ≤ δ) :
    12*h < 3*D0+94 ∧ W+D1 < 2*D0+192 := by
  have hell : ∀ i, 12*he i ≤ (3/2)*Real.log ((selectedJ m n P Q i).den:ℝ)+B := by
    intro i
    exact elliptic_budget _ _ _ _ (hheight i) (hmod i)
      (selected_log_budget m n P Q hmn hn ha hPQ hP hQ hQP hne i)
  have hh := height_budget h D0 he (fun i => Real.log ((selectedJ m n P Q i).den:ℝ)) hiso hell hfinite
  exact ⟨by linarith [CH_lt_94],(full_thickness_budget W h D0 D1 δ hh hN hδ).2⟩
end
end ArithCoh.Parshin.CianiFullThickness
