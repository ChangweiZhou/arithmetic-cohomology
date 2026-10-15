import RequestProject.Parshin.AbsoluteBudgetCorestriction.Rows.Row60
import RequestProject.Parshin.IntrinsicDescent.Local.Row60
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Rows.Row60
open ArithCoh.Parshin.AbsoluteBudgetCorestriction
abbrev u := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.u
abbrev v := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.v
abbrev delta := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.delta
abbrev cuspProduct := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.cuspProduct
def Bvalue : ℕ := 7563929422294153058624147421436898935611741545869185398423009398821740205113589967490240395185442990388290473328542718943693443128891724986907853577106472404905884024790821795150315999416064095811176929558925702164024335835867053823348135826595806105184444200357128355805562824478600813209184984424164088651488497423892641007561165200645999881198726712688782712831073898637294372434618964763896899312890801878187658072048828881268981679352261833618075769252867667462839094051842308850209342681241834724512709367684815200144090471174222529779246876944156709456405440680269682512507684510206946690301406401204040020637378762926310973171058404818425494434729689088
def contactProduct : ℕ := 47
theorem actual_Bvalue : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem unit_contact_order_47 : padicValNat 47 Bvalue=1 := Support.exact_padic_order 47 1 160934668559450065077109519605040402885356203103599689328149136145143408619438084414685965855009425327410435602734951466887094534657270744402294756959712178827784766484911102024474808498214129698110147437423951109872858209273767102624428421842463959684775408518236773527777932435714910919344361370726895503223159519657290234203429046822255316621249504525293249209171785077389241966694020526891423389635974508046545916426570827261042163390473656034427144026656758882188065830890261890429986014494507121798142752503932238300938095131366436803813763339237376796944796610218503883244844351280998865751093753217107234481646356658006616450448051166349478604994248704 _ Local.Row60.prime (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_47 : 47 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 47 1 160934668559450065077109519605040402885356203103599689328149136145143408619438084414685965855009425327410435602734951466887094534657270744402294756959712178827784766484911102024474808498214129698110147437423951109872858209273767102624428421842463959684775408518236773527777932435714910919344361370726895503223159519657290234203429046822255316621249504525293249209171785077389241966694020526891423389635974508046545916426570827261042163390473656034427144026656758882188065830890261890429986014494507121798142752503932238300938095131366436803813763339237376796944796610218503883244844351280998865751093753217107234481646356658006616450448051166349478604994248704 _ _ _ _ Local.Row60.prime (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([47]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact unit_contact_member_47
  have hp : (∏ p ∈ ([47]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([47]:List ℕ).toFinset Bvalue u v delta.natAbs hs
  simpa only [hp] using hh
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.cusp_partial_log
theorem certified_intrinsic_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hc := cusp_partial_log
  have hb := contact_partial_log
  linarith
theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel
theorem negative_intrinsic_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  · norm_num [u,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.u]
  · norm_num [v,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.v]
  · norm_num [delta,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.delta]
  · norm_num [cuspProduct,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.cuspProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
theorem actual_fixed_loss : Support.O2 Bvalue delta.natAbs-UnitSupport.O2unit Bvalue u v delta.natAbs ≤ Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by
  rw [← UnitSupport.fixed_log]
  apply UnitSupport.fixed_loss
  rw [← actual_Bvalue]
  exact CoefficientSupport.actual_support_loss u v delta.natAbs ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row60.actual_parameter.1
end ArithCoh.Parshin.IntrinsicDescent.Rows.Row60
