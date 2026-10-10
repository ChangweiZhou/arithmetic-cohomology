module

public import RequestProject.Mumford.MumfordFiniteOrder

/-!
# The 2-primary Mumford obstruction

Lemma file 2/3 for the integral issue at 2 (auditor item 3, roadmap decision C).

For the Mumford difference `T = P ⊗ D ⊗ (I0^12)⁻¹`, the obstruction to the
integral Mumford isomorphism is the class `[T]`. The **2-primary** part is
isolated as `MumfordTwoPrimary`: `T^(2^a)` principal for some `a`.

A principal power repackages as M3's `MumfordPoweredData`
(`mumfordPoweredData_of_difference_principal_pow`), and a 2-power exponent
in the Mumford-1977 datum IS 2-primary data (`mumfordTwoPrimary_of_pow_two`).
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors
open NumberField
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordFiniteOrder

namespace ArithCoh.Mumford.MumfordTwoTorsion

variable {K : Type*} [Field K] [NumberField K]

/-- The Mumford comparison holds up to 2-power torsion: `T^(2^a)` is principal
    for some `a`. This is the precise "integral issue at 2": the obstruction
    to the integral Mumford isomorphism is 2-primary. -/
def MumfordTwoPrimary (I0 P D : DetLattice K) : Prop :=
  ∃ a : ℕ, ∃ b : K, b ≠ 0 ∧
    ((mumfordDifference I0 P D).pow (2 ^ a)).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ b

/-- A principal power of the Mumford difference repackages as powered Mumford
    data. This connects the "`T^N` principal" form to M3's `MumfordPoweredData`
    input shape (the `hlattice` consumer). -/
noncomputable def mumfordPoweredData_of_difference_principal_pow (I0 P D : DetLattice K)
    (N : ℕ) (hN : N ≠ 0) (b : K) (hb : b ≠ 0)
    (h : ((mumfordDifference I0 P D).pow N).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ b) :
    MumfordPoweredData I0 P D := by
  have hT := h
  rw [DetLattice.pow_ideal, mumfordDifference_ideal, mul_pow, inv_pow] at hT
  have h12 : (I0.ideal ^ 12) ^ N = I0.ideal ^ (12 * N) := (pow_mul _ _ _).symm
  rw [h12] at hT
  have hI0 : I0.ideal ^ (12 * N) ≠ 0 := pow_ne_zero _ I0.ne_zero
  have hpow : FractionalIdeal.spanSingleton (𝓞 K)⁰ b * I0.ideal ^ (12 * N)
      = (P.ideal * D.ideal) ^ N := by
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ b * I0.ideal ^ (12 * N)
        = ((P.ideal * D.ideal) ^ N * (I0.ideal ^ (12 * N))⁻¹)
            * I0.ideal ^ (12 * N) := by rw [← hT]
      _ = (P.ideal * D.ideal) ^ N := by
          rw [mul_assoc, inv_mul_cancel₀ hI0, mul_one]
  exact { N := N, hN := hN, b := b, hb := hb, powered := hpow }

/-- If the Mumford-1977 exponent is a 2-power, the powered datum IS 2-primary
    data. This bridges M3's named input to the 2-analysis: in the 2-power case,
    the only missing input for exactness is the odd datum. -/
theorem mumfordTwoPrimary_of_pow_two (I0 P D : DetLattice K)
    (hM : MumfordPoweredData I0 P D) (a : ℕ) (ha : hM.N = 2 ^ a) :
    MumfordTwoPrimary I0 P D := by
  refine ⟨a, hM.b, hM.hb, ?_⟩
  have h := mumfordDifference_finiteOrder I0 P D hM
  rw [ha] at h
  exact h

end ArithCoh.Mumford.MumfordTwoTorsion
