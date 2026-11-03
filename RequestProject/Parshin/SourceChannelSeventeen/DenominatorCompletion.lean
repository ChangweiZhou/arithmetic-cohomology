import RequestProject.Parshin.FocusedSectionsDenominator.DenominatorLedger
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SourceChannelSeventeen.Ledger

theorem four_degree_two_weight : (4:ℚ)*2/24=1/3 := by norm_num
theorem selected_contact_weight : (4:ℚ)*2/24*(1/2)=1/6 := by norm_num

theorem raw_orders_normalize : (7:ℤ)-6=1 ∧ (-13:ℤ)-(-14)=1 := by norm_num

theorem selected_contact_minus_field :
    Real.log 17/6-(9/4)*(Real.log 17/6)= -(5/24)*Real.log 17 := by ring

/-- These new places add no nodes once their actual smooth stable fibres have
been supplied. This is scalar accounting, not a proper stable-model theorem. -/
theorem completed_nodal_budget (d : Fin 6 → ℚ)
    (h0 : d 0=3/2) (h1 : d 1=0) (h2 : d 2=0) (h3 : d 3=0)
    (h4 : d 4=1) (h5 : d 5=1) :
    (1/6)*(d 0+d 1+d 2+d 3+d 4+d 5)=7/12 := by
  rw [h0,h1,h2,h3,h4,h5]
  norm_num

theorem unchanged_boundary_subtotal :
    FocusedSectionsDenominator.Ledger.boundarySubtotal < 0 :=
  FocusedSectionsDenominator.Ledger.boundary_subtotal_negative

/-- Completing the previously unknown nodal remainder to zero turns its
previous lower bound into equality; no field-discriminant cost is added. -/
theorem completed_small_prime (remainder : ℝ) (h : remainder=0) :
    (7/12)*Real.log 17+remainder=(7/12)*Real.log 17 := by rw [h]; ring
end ArithCoh.Parshin.SourceChannelSeventeen.Ledger
