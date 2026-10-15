import RequestProject.Parshin.AbsoluteBudgetCorestriction.Rows.Row40
import RequestProject.Parshin.IntrinsicDescent.Local.Row40
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Rows.Row40
open ArithCoh.Parshin.AbsoluteBudgetCorestriction
abbrev u := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.u
abbrev v := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.v
abbrev delta := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.delta
abbrev cuspProduct := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.cuspProduct
def Bvalue : ℕ := 1214739737540245551436644366329226396258546298342210072318413929469100840583270602952315392568476742175813346856939025515917508344913832174937698157460259912930042649827928554157204366238193008584521840627626691505559231021300870444382126615687090443010601151442482440469635730069913770853795402347493093542957863558065699260486893213608033193324280107323513398293370251853918251965554710972171593967871205870828782377372282576186322365522152308512516472832
def contactProduct : ℕ := 43
theorem actual_Bvalue : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem unit_contact_order_43 : padicValNat 43 Bvalue=1 := Support.exact_padic_order 43 1 28249761338145245382247543403005265029268518566097908658567765801606996292634200068658497501592482376181705740859047105021337403370089120347388329243261858440233549995998338468772194563678907176384228851805271895478121651658159777776328525946211405651409329103313545127200830931858459787297567496453327756812973571117806959546206818921117051007541397844732869727752796554742284929431504906329571952741190834205320520404006571539216799198189588570058522624 _ Local.Row40.prime (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_43 : 43 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 43 1 28249761338145245382247543403005265029268518566097908658567765801606996292634200068658497501592482376181705740859047105021337403370089120347388329243261858440233549995998338468772194563678907176384228851805271895478121651658159777776328525946211405651409329103313545127200830931858459787297567496453327756812973571117806959546206818921117051007541397844732869727752796554742284929431504906329571952741190834205320520404006571539216799198189588570058522624 _ _ _ _ Local.Row40.prime (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([43]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact unit_contact_member_43
  have hp : (∏ p ∈ ([43]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([43]:List ℕ).toFinset Bvalue u v delta.natAbs hs
  simpa only [hp] using hh
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.cusp_partial_log
theorem certified_intrinsic_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hc := cusp_partial_log
  have hb := contact_partial_log
  linarith
theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel
theorem negative_intrinsic_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  · norm_num [u,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.u]
  · norm_num [v,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.v]
  · norm_num [delta,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.delta]
  · norm_num [cuspProduct,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.cuspProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
theorem actual_fixed_loss : Support.O2 Bvalue delta.natAbs-UnitSupport.O2unit Bvalue u v delta.natAbs ≤ Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by
  rw [← UnitSupport.fixed_log]
  apply UnitSupport.fixed_loss
  rw [← actual_Bvalue]
  exact CoefficientSupport.actual_support_loss u v delta.natAbs ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row40.actual_parameter.1
end ArithCoh.Parshin.IntrinsicDescent.Rows.Row40
