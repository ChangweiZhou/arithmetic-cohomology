import RequestProject.Parshin.AbsoluteBudgetCorestriction.Rows.Row10
import RequestProject.Parshin.IntrinsicDescent.Local.Row10
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Rows.Row10
open ArithCoh.Parshin.AbsoluteBudgetCorestriction
abbrev u := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.u
abbrev v := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.v
abbrev delta := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.delta
abbrev cuspProduct := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.cuspProduct
def Bvalue : ℕ := 293078764513413609328015054370708369263682054718527188372278852626858427527571314803818528361431057
def contactProduct : ℕ := 34121174864030517336346812345980068425344908124793695861357
theorem actual_Bvalue : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem unit_contact_order_31 : padicValNat 31 Bvalue=1 := Support.exact_padic_order 31 1 9454153693981084171871453366797044169796195313500877044267059762156723468631332735607049301981647 _ Local.Row10.prime (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_31 : 31 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 31 1 9454153693981084171871453366797044169796195313500877044267059762156723468631332735607049301981647 _ _ _ _ Local.Row10.prime (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_61 : padicValNat 61 Bvalue=1 := Support.exact_padic_order 61 1 4804569910055960808655984497880465069896427126533232596266866436505875861107726472193746366580837 _ Primality.prime_61 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_61 : 61 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 61 1 4804569910055960808655984497880465069896427126533232596266866436505875861107726472193746366580837 _ _ _ _ Primality.prime_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_113 : padicValNat 113 Bvalue=1 := Support.exact_padic_order 113 1 2593617385074456719716947383811578489059133227597585737807777456874853340951958538086889631517089 _ Primality.prime_113 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_113 : 113 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 113 1 2593617385074456719716947383811578489059133227597585737807777456874853340951958538086889631517089 _ _ _ _ Primality.prime_113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_167 : padicValNat 167 Bvalue=1 := Support.exact_padic_order 167 1 1754962661756967720527036253716816582417257812685791547139394327106936691781864160501907355457671 _ Primality.prime_167 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_167 : 167 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 167 1 1754962661756967720527036253716816582417257812685791547139394327106936691781864160501907355457671 _ _ _ _ Primality.prime_167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_1217 : padicValNat 1217 Bvalue=1 := Support.exact_padic_order 1217 1 240820677496642242668870217231477706872376380212429900059391004623548420318464515040113827741521 _ Primality.prime_1217 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_1217 : 1217 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 1217 1 240820677496642242668870217231477706872376380212429900059391004623548420318464515040113827741521 _ _ _ _ Primality.prime_1217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_5107 : padicValNat 5107 Bvalue=1 := Support.exact_padic_order 5107 1 57387657041984258728806550689388754506301557610833598663066154812386612008531684903821916655851 _ Primality.prime_5107 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_5107 : 5107 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 5107 1 57387657041984258728806550689388754506301557610833598663066154812386612008531684903821916655851 _ _ _ _ Primality.prime_5107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_20177 : padicValNat 20177 Bvalue=1 := Support.exact_padic_order 20177 1 14525388537117193305645787499167783578514251609185071535524550360651158622568831580701716229441 _ Primality.prime_20177 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_20177 : 20177 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 20177 1 14525388537117193305645787499167783578514251609185071535524550360651158622568831580701716229441 _ _ _ _ Primality.prime_20177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_115057 : padicValNat 115057 Bvalue=1 := Support.exact_padic_order 115057 1 2547248446538790419774677371830556761115638811358954156394472762429564715989216777804205988001 _ Primality.prime_115057 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_115057 : 115057 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 115057 1 2547248446538790419774677371830556761115638811358954156394472762429564715989216777804205988001 _ _ _ _ Primality.prime_115057 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_1273613839 : padicValNat 1273613839 Bvalue=1 := Support.exact_padic_order 1273613839 1 230115876209015980492981322237900376068135715914223187372478647059407798667592300560592863 _ Primality.prime_1273613839 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_1273613839 : 1273613839 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 1273613839 1 230115876209015980492981322237900376068135715914223187372478647059407798667592300560592863 _ _ _ _ Primality.prime_1273613839 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_28983410437 : padicValNat 28983410437 Bvalue=1 := Support.exact_padic_order 28983410437 1 10111948873320701452550563222412829997204447162710798290044546168908066777330415334511261 _ Primality.prime_28983410437 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_28983410437 : 28983410437 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 28983410437 1 10111948873320701452550563222412829997204447162710798290044546168908066777330415334511261 _ _ _ _ Primality.prime_28983410437 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_1795246961919449 : padicValNat 1795246961919449 Bvalue=1 := Support.exact_padic_order 1795246961919449 1 163252616899046879362913067305483277430108826553078932022699567548533693267530092793 _ Primality.prime_1795246961919449 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_1795246961919449 : 1795246961919449 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 1795246961919449 1 163252616899046879362913067305483277430108826553078932022699567548533693267530092793 _ _ _ _ Primality.prime_1795246961919449 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([31, 61, 113, 167, 1217, 5107, 20177, 115057, 1273613839, 28983410437, 1795246961919449]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact unit_contact_member_31
    · exact unit_contact_member_61
    · exact unit_contact_member_113
    · exact unit_contact_member_167
    · exact unit_contact_member_1217
    · exact unit_contact_member_5107
    · exact unit_contact_member_20177
    · exact unit_contact_member_115057
    · exact unit_contact_member_1273613839
    · exact unit_contact_member_28983410437
    · exact unit_contact_member_1795246961919449
  have hp : (∏ p ∈ ([31, 61, 113, 167, 1217, 5107, 20177, 115057, 1273613839, 28983410437, 1795246961919449]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([31, 61, 113, 167, 1217, 5107, 20177, 115057, 1273613839, 28983410437, 1795246961919449]:List ℕ).toFinset Bvalue u v delta.natAbs hs
  simpa only [hp] using hh
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.cusp_partial_log
theorem certified_intrinsic_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hc := cusp_partial_log
  have hb := contact_partial_log
  linarith
theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel
theorem negative_intrinsic_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  · norm_num [u,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.u]
  · norm_num [v,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.v]
  · norm_num [delta,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.delta]
  · norm_num [cuspProduct,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.cuspProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
theorem actual_fixed_loss : Support.O2 Bvalue delta.natAbs-UnitSupport.O2unit Bvalue u v delta.natAbs ≤ Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by
  rw [← UnitSupport.fixed_log]
  apply UnitSupport.fixed_loss
  rw [← actual_Bvalue]
  exact CoefficientSupport.actual_support_loss u v delta.natAbs ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row10.actual_parameter.1
end ArithCoh.Parshin.IntrinsicDescent.Rows.Row10
