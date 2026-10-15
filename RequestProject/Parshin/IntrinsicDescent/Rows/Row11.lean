import RequestProject.Parshin.AbsoluteBudgetCorestriction.Rows.Row11
import RequestProject.Parshin.IntrinsicDescent.Local.Row11
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Rows.Row11
open ArithCoh.Parshin.AbsoluteBudgetCorestriction
abbrev u := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.u
abbrev v := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.v
abbrev delta := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.delta
abbrev cuspProduct := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.cuspProduct
def Bvalue : ℕ := 4079481878950227113705554636046217276151781855657012748267505769935184749677267754689400003300224122878141433908011516589189890048
def contactProduct : ℕ := 19902180123376263803898987886937
theorem actual_Bvalue : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem unit_contact_order_31 : padicValNat 31 Bvalue=1 := Support.exact_padic_order 31 1 131596189643555713345340472130523137940380059859903637040887282901134991925073153377077419461297552350907788190581016664167415808 _ Local.Row11.prime (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_31 : 31 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 31 1 131596189643555713345340472130523137940380059859903637040887282901134991925073153377077419461297552350907788190581016664167415808 _ _ _ _ Local.Row11.prime (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_167 : padicValNat 167 Bvalue=1 := Support.exact_padic_order 167 1 24428035203294773135961405006264774108693304524892291905793447724162782932199208111912574870061222292683481640167733632270598144 _ Primality.prime_167 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_167 : 167 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 167 1 24428035203294773135961405006264774108693304524892291905793447724162782932199208111912574870061222292683481640167733632270598144 _ _ _ _ Primality.prime_167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_2671 : padicValNat 2671 Bvalue=1 := Support.exact_padic_order 2671 1 1527323803425768294161570436557924850674572016344819448995696656658624017101185980789741671022173014930041719920633289625305088 _ Primality.prime_2671 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_2671 : 2671 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 2671 1 1527323803425768294161570436557924850674572016344819448995696656658624017101185980789741671022173014930041719920633289625305088 _ _ _ _ Primality.prime_2671 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_1439290966023383515494511 : padicValNat 1439290966023383515494511 Bvalue=1 := Support.exact_padic_order 1439290966023383515494511 1 2834369127058044495018270847213592163438841441441325265363081559788027567789081912451365437799351994810368 _ Primality.prime_1439290966023383515494511 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_1439290966023383515494511 : 1439290966023383515494511 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 1439290966023383515494511 1 2834369127058044495018270847213592163438841441441325265363081559788027567789081912451365437799351994810368 _ _ _ _ Primality.prime_1439290966023383515494511 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([31, 167, 2671, 1439290966023383515494511]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact unit_contact_member_31
    · exact unit_contact_member_167
    · exact unit_contact_member_2671
    · exact unit_contact_member_1439290966023383515494511
  have hp : (∏ p ∈ ([31, 167, 2671, 1439290966023383515494511]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([31, 167, 2671, 1439290966023383515494511]:List ℕ).toFinset Bvalue u v delta.natAbs hs
  simpa only [hp] using hh
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.cusp_partial_log
theorem certified_intrinsic_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hc := cusp_partial_log
  have hb := contact_partial_log
  linarith
theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel
theorem negative_intrinsic_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  · norm_num [u,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.u]
  · norm_num [v,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.v]
  · norm_num [delta,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.delta]
  · norm_num [cuspProduct,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.cuspProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
theorem actual_fixed_loss : Support.O2 Bvalue delta.natAbs-UnitSupport.O2unit Bvalue u v delta.natAbs ≤ Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by
  rw [← UnitSupport.fixed_log]
  apply UnitSupport.fixed_loss
  rw [← actual_Bvalue]
  exact CoefficientSupport.actual_support_loss u v delta.natAbs ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row11.actual_parameter.1
end ArithCoh.Parshin.IntrinsicDescent.Rows.Row11
