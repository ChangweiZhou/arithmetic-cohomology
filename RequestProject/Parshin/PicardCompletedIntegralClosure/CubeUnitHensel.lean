import Mathlib.RingTheory.Henselian
import RequestProject.Parshin.PicardToricIntegration.KummerUnit
import Mathlib.Tactic

/-!
# Henselian production of a cube unit from a residue root

The completed Picard cubic-cover injection previously took the unit cube root
`gamma` as an explicit input. This theorem derives it by ordinary Hensel
lifting from an actual simple approximate root. The base must be proved
Henselian in the eventual geometric application (complete local rings are);
the result is a general producer, not a claim about global blowup schemes.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardCompletedIntegralClosure

open Polynomial

variable {B : Type*} [CommRing B] [HenselianLocalRing B]

/-- The Henselian lifting of X³-c from an approximate *unit* cube root,
valid whenever 3 is invertible. It constructs a genuine unit with the
exact cubic relation. -/
theorem henselian_cube_unit
    (c : Bˣ) (a₀ : B)
    (hroot : a₀ ^ 3 - (c : B) ∈ IsLocalRing.maximalIdeal B)
    (hunit : IsUnit a₀)
    (hthree : IsUnit (3 : B)) :
    ∃ gamma : Bˣ, (gamma : B)^3 = (c : B) := by
  let p : Polynomial B := X ^ 3 - C (c : B)
  have hp : p.Monic := by
    simpa only [p] using monic_X_pow_sub_C (c : B) (by decide : 3 ≠ 0)
  have hval : Polynomial.eval a₀ p ∈ IsLocalRing.maximalIdeal B := by
    simpa [p] using hroot
  have hder : Polynomial.eval a₀ (Polynomial.derivative p) =
      (3 : B) * a₀^2 := by
    simp [p, Polynomial.derivative_pow, Polynomial.derivative_C]
  have hsimple : IsUnit (Polynomial.eval a₀ (Polynomial.derivative p)) := by
    rw [hder]
    exact hthree.mul (hunit.pow 2)
  obtain ⟨a, ha, _⟩ :=
    HenselianLocalRing.is_henselian p hp a₀ hval hsimple
  have hc : a^3 = (c : B) := by
    have hh : a^3 - (c : B) = 0 := by
      simpa [p] using ha
    exact sub_eq_zero.mp hh
  have hu : IsUnit a := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp
    (hc.symm ▸ c.isUnit)
  refine ⟨hu.unit, ?_⟩
  simpa only [IsUnit.unit_spec] using hc

end ArithCoh.Parshin.PicardCompletedIntegralClosure
