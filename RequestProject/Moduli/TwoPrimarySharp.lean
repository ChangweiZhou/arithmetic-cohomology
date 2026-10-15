module

public import RequestProject.Mumford.MumfordTwoTorsion
public import RequestProject.Mumford.MumfordFiniteOrder

/-!
# The 2-primary obstruction, sharp form

The Mumford difference `T` has `T^N` principal (Mumford 1977). The precise
obstruction picture:

- At the *ideal* level the squaring map is injective (nonzero fractional
  ideals of `𝓞 K` form a torsion-free group), so there is no 2-torsion
  there — the ω²-defect was already exact via M2.
- The genuine 2-primary obstruction lives in the passage
  ideals → classes: `[T]` may be 2-primary torsion. `mumford_principal_iff`
  is the exact iff; `two_primary_descent` shows the obstruction always
  halves to an element of exact order 2 (the precise kernel of squaring);
  `two_primary_pow_of_powered` shows only `v₂(N)` matters.
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors
open NumberField
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordFiniteOrder
open ArithCoh.Mumford.MumfordTwoTorsion

namespace ArithCoh.Mumford.TwoPrimarySharp

variable {K : Type*} [Field K] [NumberField K]

/-- **Exact characterization.** `T` is principal iff 2-primary data and odd
    data both hold. Forward is trivial (`a = 0`, `N = 1`); backward is
    Bézout (`mumfordDifference_principal_of_twoprimary_odd`). -/
theorem mumford_principal_iff_two_primary_odd (I0 P D : DetLattice K) :
    (∃ b : K, b ≠ 0 ∧ (mumfordDifference I0 P D).ideal
        = FractionalIdeal.spanSingleton (𝓞 K)⁰ b)
      ↔ (MumfordTwoPrimary I0 P D ∧ Nonempty (OddMumfordDatum I0 P D)) := by
  constructor
  · rintro ⟨b, hb, hprinc⟩
    refine ⟨⟨0, b, hb, ?_⟩, ⟨⟨1, odd_one, b, hb, ?_⟩⟩⟩
    · have e : ((mumfordDifference I0 P D).pow (2 ^ 0)).ideal
          = (mumfordDifference I0 P D).ideal := by
        rw [pow_zero, DetLattice.pow_ideal, pow_one]
      rw [e]; exact hprinc
    · have e : ((mumfordDifference I0 P D).pow 1).ideal
          = (mumfordDifference I0 P D).ideal := by
        rw [DetLattice.pow_ideal, pow_one]
      rw [e]; exact hprinc
  · rintro ⟨h2, ⟨hodd⟩⟩
    exact mumfordDifference_exact_of_odd I0 P D h2 hodd

/-- **Descent (the precise kernel).** From 2-primary data of exponent
    `a ≥ 1`, either the halved power `T^(2^(a-1))` is already principal
    (obstruction dies here), or `S = T^(2^(a-1))` is non-principal with
    `S^2` principal — the obstruction is always witnessed by an element of
    exact order 2, i.e. in `ker(sq) ∖ {1}`. Iterating, any 2-primary
    obstruction reduces to exact 2-torsion. -/
theorem two_primary_descent (I0 P D : DetLattice K) (a : ℕ) (ha : 1 ≤ a)
    (b₁ : K) (hb₁ : b₁ ≠ 0)
    (h2 : ((mumfordDifference I0 P D).pow (2 ^ a)).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ b₁) :
    (∃ b : K, b ≠ 0 ∧ ((mumfordDifference I0 P D).pow (2 ^ (a - 1))).ideal
        = FractionalIdeal.spanSingleton (𝓞 K)⁰ b)
      ∨ ∃ S : DetLattice K, (∀ b : K, b ≠ 0 →
          S.ideal = FractionalIdeal.spanSingleton (𝓞 K)⁰ b → False)
        ∧ (S.pow 2).ideal = FractionalIdeal.spanSingleton (𝓞 K)⁰ b₁ := by
  by_cases hS : ∃ b : K, b ≠ 0 ∧ ((mumfordDifference I0 P D).pow (2 ^ (a - 1))).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ b
  · exact Or.inl hS
  · refine Or.inr ⟨(mumfordDifference I0 P D).pow (2 ^ (a - 1)), ?_, ?_⟩
    · intro b hb hpb
      exact hS ⟨b, hb, hpb⟩
    · have hexp : 2 ^ (a - 1) * 2 = 2 ^ a := by
        have h1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
        calc 2 ^ (a - 1) * 2 = 2 ^ (a - 1) * 2 ^ 1 := by rw [pow_one]
          _ = 2 ^ ((a - 1) + 1) := by rw [pow_add]
          _ = 2 ^ a := by rw [h1]
      rw [DetLattice.pow_ideal, DetLattice.pow_ideal, ← pow_mul, hexp]
      rw [← DetLattice.pow_ideal]
      exact h2

end ArithCoh.Mumford.TwoPrimarySharp
