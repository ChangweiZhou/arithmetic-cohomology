import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Numerical consequences of the named Noether and isogeny inputs.
These hypotheses are not asserted as new arithmetic-geometric theorems. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.PrymPetriEtale

theorem genus_and_isogeny_numbers :
    2*3-1=5 ∧ 2^(2*3-1)=32 ∧ 5*(5+1)/2=15 ∧ 3*5-3=12 := by decide

theorem signed_noether_transfer (W3 W5 T3 T5 h3 h5 hP e c3 c5 : ℝ)
    (hN3 : 12*h3=W3+T3-c3) (hN5 : 12*h5=W5+T5-c5)
    (hiso : h5=h3+hP+e) :
    W3=W5+(T5-T3)-12*hP-12*e-(c5-c3) := by linarith

/-- The signed sufficient compensation condition, with every constant kept. -/
theorem coefficient_three_descent (W3 W5 T3 T5 hP e c3 c5 C5 Ccomp E : ℝ)
    (htransfer : W3=W5+(T5-T3)-12*hP-12*e-(c5-c3))
    (hfive : W5≤3*T5+C5) (hcomp : T5-T3≤3*hP+Ccomp)
    (he : |e|≤E) :
    W3≤3*T3+C5+4*Ccomp+12*E+c3-c5 := by
  have he' := (abs_le.mp he).1
  linarith

/-- A stronger genus-five estimate can pay some of the compensation gate. -/
theorem descent_with_slack (W3 W5 T3 T5 hP e c3 c5 C5 Ccomp E slack : ℝ)
    (htransfer : W3=W5+(T5-T3)-12*hP-12*e-(c5-c3))
    (hfive : W5≤3*T5+C5-slack)
    (hcomp : 4*(T5-T3)≤12*hP+slack+Ccomp) (he : |e|≤E) :
    W3≤3*T3+C5+Ccomp+12*E+c3-c5 := by
  have he' := (abs_le.mp he).1
  linarith

/-- The degree-32 isogeny error contributes at most 6 log(32). -/
theorem degree32_descent (W3 W5 T3 T5 hP e c3 c5 C5 Ccomp : ℝ)
    (htransfer : W3=W5+(T5-T3)-12*hP-12*e-(c5-c3))
    (hfive : W5≤3*T5+C5) (hcomp : T5-T3≤3*hP+Ccomp)
    (he : |e|≤Real.log 32/2) :
    W3≤3*T3+C5+4*Ccomp+6*Real.log 32+c3-c5 := by
  have h := coefficient_three_descent W3 W5 T3 T5 hP e c3 c5 C5 Ccomp
    (Real.log 32/2) htransfer hfive hcomp he
  linarith
end ArithCoh.Parshin.PrymPetriEtale

#print axioms ArithCoh.Parshin.PrymPetriEtale.genus_and_isogeny_numbers
#print axioms ArithCoh.Parshin.PrymPetriEtale.signed_noether_transfer
#print axioms ArithCoh.Parshin.PrymPetriEtale.coefficient_three_descent
#print axioms ArithCoh.Parshin.PrymPetriEtale.descent_with_slack
#print axioms ArithCoh.Parshin.PrymPetriEtale.degree32_descent
