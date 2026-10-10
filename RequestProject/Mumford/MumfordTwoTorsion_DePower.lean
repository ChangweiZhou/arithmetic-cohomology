module

public import RequestProject.Mumford.MumfordFiniteOrder

/-!
# Bézout de-powering at 2

Lemma file 3/3 for the integral issue at 2 (auditor item 3, roadmap decision C).

**De-powering** (`mumfordDifference_principal_of_twoprimary_odd`): 2-primary
Mumford data plus an odd-exponent principal power force the Mumford difference
itself principal, via Bézout (`coprimeScalar_lattice`): `2^a` and the odd `N`
are coprime, so the 2-torsion and the odd torsion both die, leaving an
explicit generator.

The odd-exponent datum is the precise missing geometric input
(`OddMumfordDatum`): decision C's "up to squares" only ever produces
even-exponent data, so the odd side must come from geometry.
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors
open NumberField
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordFiniteOrder

namespace ArithCoh.Mumford.MumfordTwoTorsion

variable {K : Type*} [Field K] [NumberField K]

/-- **De-powering at 2.** 2-primary Mumford data plus an odd-exponent principal
    power force the Mumford difference itself principal, via Bézout
    (`coprimeScalar_lattice`): `2^a` and the odd `N` are coprime, so the
    2-torsion and the odd torsion both die, leaving an explicit generator. -/
theorem mumfordDifference_principal_of_twoprimary_odd (I0 P D : DetLattice K)
    (a : ℕ) (b₁ : K) (hb₁ : b₁ ≠ 0)
    (h2 : ((mumfordDifference I0 P D).pow (2 ^ a)).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ b₁)
    (N : ℕ) (hodd : Odd N) (b₂ : K) (hb₂ : b₂ ≠ 0)
    (hN : ((mumfordDifference I0 P D).pow N).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ b₂) :
    (mumfordDifference I0 P D).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ (coprimeScalar (2 ^ a) N b₁ b₂) := by
  have hT := (mumfordDifference I0 P D).ne_zero
  have h1one : (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := one_ne_zero
  have hm : FractionalIdeal.spanSingleton (𝓞 K)⁰ b₁
        * (1 : FractionalIdeal (𝓞 K)⁰ K) ^ (2 ^ a)
      = (mumfordDifference I0 P D).ideal ^ (2 ^ a) := by
    rw [one_pow, mul_one]
    exact h2.symm
  have hn : FractionalIdeal.spanSingleton (𝓞 K)⁰ b₂
        * (1 : FractionalIdeal (𝓞 K)⁰ K) ^ N
      = (mumfordDifference I0 P D).ideal ^ N := by
    rw [one_pow, mul_one]
    exact hN.symm
  have hcop : Nat.Coprime (2 ^ a) N := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero ha)]
      exact Nat.coprime_two_left.mpr hodd
  have key := coprimeScalar_lattice hcop h1one hT hb₁ hb₂ hm hn
  rw [mul_one] at key
  exact key.symm

/-- **Named hypothesis: odd-exponent Mumford data.** A principal power of the
    Mumford difference at an ODD exponent. This is the precise missing input
    that kills the 2-torsion: decision C's "up to squares" only ever produces
    even-exponent data, so the odd side must come from geometry. -/
structure OddMumfordDatum (I0 P D : DetLattice K) where
  N : ℕ
  hN : Odd N
  b : K
  hb : b ≠ 0
  powered : ((mumfordDifference I0 P D).pow N).ideal
    = FractionalIdeal.spanSingleton (𝓞 K)⁰ b

end ArithCoh.Mumford.MumfordTwoTorsion
