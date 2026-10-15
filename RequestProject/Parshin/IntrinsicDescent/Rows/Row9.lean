import RequestProject.Parshin.AbsoluteBudgetCorestriction.Rows.Row9
import RequestProject.Parshin.IntrinsicDescent.Local.Row9
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Rows.Row9
open ArithCoh.Parshin.AbsoluteBudgetCorestriction
abbrev u := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.u
abbrev v := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.v
abbrev delta := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.delta
abbrev cuspProduct := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.cuspProduct
def Bvalue : ℕ := 2024785802824031547148607922372833269082210118342804748538278761268257719840170018819663389710522286445873713
def contactProduct : ℕ := 96212202338658214517786028917864347267087504166152057
theorem actual_Bvalue : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem unit_contact_order_71 : padicValNat 71 Bvalue=1 := Support.exact_padic_order 71 1 28518109898930021790825463695392017874397325610462038711806743116454334082255915758023428024091863189378503 _ Local.Row9.prime (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_71 : 71 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 71 1 28518109898930021790825463695392017874397325610462038711806743116454334082255915758023428024091863189378503 _ _ _ _ Local.Row9.prime (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_269 : padicValNat 269 Bvalue=1 := Support.exact_padic_order 269 1 7527084768862570807243895622203841149004498581200017652558657105086459925056394122006183604871830061137077 _ Primality.prime_269 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_269 : 269 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 269 1 7527084768862570807243895622203841149004498581200017652558657105086459925056394122006183604871830061137077 _ _ _ _ Primality.prime_269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_22273 : padicValNat 22273 Bvalue=1 := Support.exact_padic_order 22273 1 90907637176133953537853361575577302971409783969056918625164044415581992539854084264340833731896120255281 _ Primality.prime_22273 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_22273 : 22273 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 22273 1 90907637176133953537853361575577302971409783969056918625164044415581992539854084264340833731896120255281 _ _ _ _ Primality.prime_22273 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_208433 : padicValNat 208433 Bvalue=1 := Support.exact_padic_order 208433 1 9714324520704646323512149814918142852054185845536957912318484890915822925545235249790884311555858652161 _ Primality.prime_208433 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_208433 : 208433 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 208433 1 9714324520704646323512149814918142852054185845536957912318484890915822925545235249790884311555858652161 _ _ _ _ Primality.prime_208433 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_209569 : padicValNat 209569 Bvalue=1 := Support.exact_padic_order 209569 1 9661666576755300388648168013269296838187948209624537734771262740521058552744776273302174413727804620177 _ Primality.prime_209569 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_209569 : 209569 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 209569 1 9661666576755300388648168013269296838187948209624537734771262740521058552744776273302174413727804620177 _ _ _ _ Primality.prime_209569 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_1113773 : padicValNat 1113773 Bvalue=1 := Support.exact_padic_order 1113773 1 1817951955042932040145171343148768437627963793648081564679947135788224099381265319611503771154914229781 _ Primality.prime_1113773 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_1113773 : 1113773 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 1113773 1 1817951955042932040145171343148768437627963793648081564679947135788224099381265319611503771154914229781 _ _ _ _ Primality.prime_1113773 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_2355682937 : padicValNat 2355682937 Bvalue=1 := Support.exact_padic_order 2355682937 1 859532397599580502097344827171379757326913183963349626511421626546449667576876462649210669097155449 _ Primality.prime_2355682937 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_2355682937 : 2355682937 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 2355682937 1 859532397599580502097344827171379757326913183963349626511421626546449667576876462649210669097155449 _ _ _ _ Primality.prime_2355682937 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_1973484718873395983 : padicValNat 1973484718873395983 Bvalue=1 := Support.exact_padic_order 1973484718873395983 1 1025995176684176117980597020900795117829581602528749096864790953021036470644134499379781311 _ Primality.prime_1973484718873395983 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_1973484718873395983 : 1973484718873395983 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 1973484718873395983 1 1025995176684176117980597020900795117829581602528749096864790953021036470644134499379781311 _ _ _ _ Primality.prime_1973484718873395983 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([71, 269, 22273, 208433, 209569, 1113773, 2355682937, 1973484718873395983]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact unit_contact_member_71
    · exact unit_contact_member_269
    · exact unit_contact_member_22273
    · exact unit_contact_member_208433
    · exact unit_contact_member_209569
    · exact unit_contact_member_1113773
    · exact unit_contact_member_2355682937
    · exact unit_contact_member_1973484718873395983
  have hp : (∏ p ∈ ([71, 269, 22273, 208433, 209569, 1113773, 2355682937, 1973484718873395983]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([71, 269, 22273, 208433, 209569, 1113773, 2355682937, 1973484718873395983]:List ℕ).toFinset Bvalue u v delta.natAbs hs
  simpa only [hp] using hh
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.cusp_partial_log
theorem certified_intrinsic_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hc := cusp_partial_log
  have hb := contact_partial_log
  linarith
theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel
theorem negative_intrinsic_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  · norm_num [u,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.u]
  · norm_num [v,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.v]
  · norm_num [delta,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.delta]
  · norm_num [cuspProduct,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.cuspProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
theorem actual_fixed_loss : Support.O2 Bvalue delta.natAbs-UnitSupport.O2unit Bvalue u v delta.natAbs ≤ Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by
  rw [← UnitSupport.fixed_log]
  apply UnitSupport.fixed_loss
  rw [← actual_Bvalue]
  exact CoefficientSupport.actual_support_loss u v delta.natAbs ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row9.actual_parameter.1
end ArithCoh.Parshin.IntrinsicDescent.Rows.Row9
