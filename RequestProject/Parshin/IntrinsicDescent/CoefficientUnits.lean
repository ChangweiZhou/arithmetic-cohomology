import RequestProject.Parshin.IntrinsicDescent.Model
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.IntrinsicDescent.CoefficientUnits
open Certificate Model

def sourceUnits (p : ℕ) : Prop :=
  (∀ j : Fin 3, ∀ n : Fin ((sourceParameters j).1.length),
    (((sourceParameters j).1.get n).re.den:ZMod p) ≠ 0 ∧
    (((sourceParameters j).1.get n).im.den:ZMod p) ≠ 0) ∧
  (∀ j : Fin 3, ∀ n : Fin ((sourceParameters j).2.length),
    (((sourceParameters j).2.get n).re.den:ZMod p) ≠ 0 ∧
    (((sourceParameters j).2.get n).im.den:ZMod p) ≠ 0) ∧
  (∀ j : Fin 12, ∀ t : Fin 4,
    ((Deck.matrix j t).re.den:ZMod p) ≠ 0 ∧
    ((Deck.matrix j t).im.den:ZMod p) ≠ 0)

def witnessPrimes : Fin 6 → ℕ := ![31,71,137,43,47,457]

/-- Every rational coefficient is integral at every selected witness prime.
This is separate from the checks that the EVALUATED parameter denominators
are units, and covers both numerator and denominator coefficient lists. -/
theorem all_coefficient_units : ∀ j : Fin 6, sourceUnits (witnessPrimes j) := by
  unfold sourceUnits
  decide +kernel
end ArithCoh.Parshin.IntrinsicDescent.CoefficientUnits
