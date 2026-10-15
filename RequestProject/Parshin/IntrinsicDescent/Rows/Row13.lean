import RequestProject.Parshin.AbsoluteBudgetCorestriction.Rows.Row13
import RequestProject.Parshin.IntrinsicDescent.Local.Row13
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Rows.Row13
open ArithCoh.Parshin.AbsoluteBudgetCorestriction
abbrev u := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.u
abbrev v := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.v
abbrev delta := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.delta
abbrev cuspProduct := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.cuspProduct
def Bvalue : ℕ := 145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728
def contactProduct : ℕ := 468037783
theorem actual_Bvalue : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem unit_contact_order_31 : padicValNat 31 Bvalue=1 := Support.exact_padic_order 31 1 4689760016741715903777446831761726148927253145218217343656135212895997432532090817535916117735071573976127019062589087162860380969956972482265088 _ Local.Row13.prime (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_31 : 31 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 31 1 4689760016741715903777446831761726148927253145218217343656135212895997432532090817535916117735071573976127019062589087162860380969956972482265088 _ _ _ _ Local.Row13.prime (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_15097993 : padicValNat 15097993 Bvalue=1 := Support.exact_padic_order 15097993 1 9629264003433647970104427243052338851709948964856768555485500066119776344345557409094930673884086367854319285413648138666422206585250512896 _ Primality.prime_15097993 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_15097993 : 15097993 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 15097993 1 9629264003433647970104427243052338851709948964856768555485500066119776344345557409094930673884086367854319285413648138666422206585250512896 _ _ _ _ Primality.prime_15097993 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([31, 15097993]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact unit_contact_member_31
    · exact unit_contact_member_15097993
  have hp : (∏ p ∈ ([31, 15097993]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([31, 15097993]:List ℕ).toFinset Bvalue u v delta.natAbs hs
  simpa only [hp] using hh
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.cusp_partial_log
theorem certified_intrinsic_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hc := cusp_partial_log
  have hb := contact_partial_log
  linarith
theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel
theorem negative_intrinsic_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  · norm_num [u,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.u]
  · norm_num [v,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.v]
  · norm_num [delta,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.delta]
  · norm_num [cuspProduct,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.cuspProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
theorem actual_fixed_loss : Support.O2 Bvalue delta.natAbs-UnitSupport.O2unit Bvalue u v delta.natAbs ≤ Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by
  rw [← UnitSupport.fixed_log]
  apply UnitSupport.fixed_loss
  rw [← actual_Bvalue]
  exact CoefficientSupport.actual_support_loss u v delta.natAbs ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row13.actual_parameter.1
end ArithCoh.Parshin.IntrinsicDescent.Rows.Row13
