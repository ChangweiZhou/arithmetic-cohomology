import RequestProject.Parshin.IterationThirtyOne.Radical

set_option autoImplicit false
namespace ArithCoh.Parshin.IterationThirtyOne

def pellPair : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 => let p := pellPair n; (3*p.1+2*p.2,4*p.1+3*p.2)

theorem pellPair_equation (n : ℕ) : (pellPair n).2^2+1=2*(pellPair n).1^2 := by
  induction n with
  | zero => norm_num [pellPair]
  | succ n ih => simp only [pellPair]; nlinarith

theorem pellPair_positive (n : ℕ) : 0<(pellPair n).1 ∧ 0<(pellPair n).2 := by
  induction n with
  | zero => norm_num [pellPair]
  | succ n ih => simp only [pellPair]; constructor <;> omega

theorem pellPair_strict : StrictMono (fun n => (pellPair n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := pellPair_positive n
  simp only [pellPair]
  omega

theorem pellPair_at_least_five (n : ℕ) : 5 ≤ (pellPair (n+1)).1 := by
  have h' := pellPair_strict.monotone (Nat.succ_le_succ (Nat.zero_le n))
  norm_num [pellPair] at h'
  exact h'

theorem pellPair_radical_bound (q n : ℕ) :
    reducedCost q (pellPair (n+1)).1 ≤ 20*Real.log (pellPair (n+1)).1 +
      6*Real.log 2 + 7*Real.log 3 :=
  pell_reducedCost_bound q _ _ (pellPair_at_least_five n) (pellPair_equation (n+1))

/-- Infinitely many distinct parameters, rather than a finite Pell table. -/
theorem pellPair_infinite : Set.Infinite (Set.range (fun n => (pellPair (n+1)).1)) := by
  apply Set.infinite_range_of_injective
  exact pellPair_strict.injective.comp (fun _ _ h => Nat.succ.inj h)

end ArithCoh.Parshin.IterationThirtyOne
