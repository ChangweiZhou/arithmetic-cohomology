module
public import RequestProject.Parshin.AbelJacobiYuanDGH
public import Mathlib.Topology.Order.Compact
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.YuanDGHQuantitative

/-- Necessary dimension count only; this does not establish generic Betti rank. -/
theorem genus_three_rank_dimension (m : ℕ) :
    2*(7+m) ≤ 6*m ↔ 4 ≤ m := by omega

theorem distinct_thresholds : (6+1 : ℕ) = 7 ∧ 6+3 = 9 ∧ 7+3 = 10 := by decide

theorem theta_fibre_degree : (24*4 : ℕ) = 96 ∧ Nat.factorial 3*2^3 = 48 := by decide

/-- Mixed-term coefficients for geometric and absolute arithmetic dimensions.
Ntop is the actual base intersection number, supplied independently. -/
theorem genus_three_mixed_coefficients (Ntop : ℝ) (hN : 0 < Ntop) :
    0 < (Nat.choose 9 3 : ℝ)*128^3*384^6*48*Ntop ∧
    0 < (Nat.choose 10 3 : ℝ)*128^3*384^7*48*Ntop := by
  norm_num [Nat.choose] <;> positivity

/-- The projection-formula lower bound is an explicit geometric input. -/
theorem fibre_power_positive (d m : ℕ) (M V : ℝ) (hM : 0 < M)
    (hV : (Nat.factorial (d+m) : ℝ) / 2^d * 96^(m-d) * M ≤ V) :
    0 < V := by
  have hfac : (0 : ℝ) < Nat.factorial (d+m) := by exact_mod_cast Nat.factorial_pos _
  have hp : (0 : ℝ) < (Nat.factorial (d+m) : ℝ) / 2^d * 96^(m-d) * M := by positivity
  exact lt_of_lt_of_le hp hV

/-- Numerical Siu consumer; existence of adelic volume and its bound is not supplied. -/
theorem siu_ratio_positive (V I epsilon volume : ℝ) (n : ℕ)
    (hI : 0 < I) (hn : 0 < n)
    (he : epsilon < V / ((n : ℝ)*I))
    (hvol : V-(n : ℝ)*epsilon*I ≤ volume) : 0 < volume := by
  have hden : (0 : ℝ) < (n : ℝ)*I := by positivity
  have hmul := (lt_div_iff₀ hden).mp he
  nlinarith

theorem explicit_ratio_choice (V I : ℝ) (n : ℕ)
    (hV : 0 < V) (hI : 0 < I) (hn : 0 < n) :
    0 < V / (2*((n : ℝ)*I)) ∧
    V / (2*((n : ℝ)*I)) < V / ((n : ℝ)*I) := by
  have hd : (0 : ℝ) < (n : ℝ)*I := by positivity
  constructor
  · positivity
  · apply (div_lt_div_iff₀ (by positivity) hd).mpr
    nlinarith

/-- A continuous positive scalar coercivity function has a positive bound on a compact set.
Applying this to a Betti minimum eigenvalue still requires continuity and positivity. -/
theorem compact_positive_bound {X : Type*} [TopologicalSpace X]
    (K : Set X) (f : X → ℝ) (hK : IsCompact K) (hne : K.Nonempty)
    (hf : ContinuousOn f K) (hp : ∀ x ∈ K, 0 < f x) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x ∈ K, epsilon ≤ f x := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf
  exact ⟨f x, hp x hx, hmin⟩

end ArithCoh.Parshin.YuanDGHQuantitative
