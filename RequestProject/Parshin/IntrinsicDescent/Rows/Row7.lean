import RequestProject.Parshin.AbsoluteBudgetCorestriction.Rows.Row7
import RequestProject.Parshin.IntrinsicDescent.Local.Row7
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Rows.Row7
open ArithCoh.Parshin.AbsoluteBudgetCorestriction
abbrev u := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.u
abbrev v := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.v
abbrev delta := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.delta
abbrev cuspProduct := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.cuspProduct
def Bvalue : ℕ := 691655970919719816281634194680514695572345914536930545480019788949916596662675444302388810292833
def contactProduct : ℕ := 4503365859573456355395222365486910212842709284442995003289774535707356556324024682036817
theorem actual_Bvalue : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem unit_contact_order_31 : padicValNat 31 Bvalue=1 := Support.exact_padic_order 31 1 22311482932894187621988199828403699857172448856030017596129670611287632150408885300077058396543 _ Local.Row7.prime (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_31 : 31 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 31 1 22311482932894187621988199828403699857172448856030017596129670611287632150408885300077058396543 _ _ _ _ Local.Row7.prime (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_463 : padicValNat 463 Bvalue=1 := Support.exact_padic_order 463 1 1493857388595507162595322234731133251776125085392938543153390472893988329725000959616390518991 _ Primality.prime_463 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_463 : 463 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 463 1 1493857388595507162595322234731133251776125085392938543153390472893988329725000959616390518991 _ _ _ _ Primality.prime_463 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_588836473 : padicValNat 588836473 Bvalue=1 := Support.exact_padic_order 588836473 1 1174614689534898794018206468471450639186791533100108330891418454899135632623550892545321 _ Primality.prime_588836473 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_588836473 : 588836473 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 588836473 1 1174614689534898794018206468471450639186791533100108330891418454899135632623550892545321 _ _ _ _ Primality.prime_588836473 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_516138985096682683657 : padicValNat 516138985096682683657 Bvalue=1 := Support.exact_padic_order 516138985096682683657 1 1340057602488909941608152422249699570900926855312484469352275420770250556569 _ Primality.prime_516138985096682683657 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_516138985096682683657 : 516138985096682683657 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 516138985096682683657 1 1340057602488909941608152422249699570900926855312484469352275420770250556569 _ _ _ _ Primality.prime_516138985096682683657 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_15376867097857158823801 : padicValNat 15376867097857158823801 Bvalue=1 := Support.exact_padic_order 15376867097857158823801 1 44980291922800414782232345286927694185110590497567602444500478437548987433 _ Primality.prime_15376867097857158823801 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_15376867097857158823801 : 15376867097857158823801 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 15376867097857158823801 1 44980291922800414782232345286927694185110590497567602444500478437548987433 _ _ _ _ Primality.prime_15376867097857158823801 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem unit_contact_order_67137523781653603284219690581449 : padicValNat 67137523781653603284219690581449 Bvalue=1 := Support.exact_padic_order 67137523781653603284219690581449 1 10302077466680798502760108146303464279037614168535450335966201817 _ Primality.prime_67137523781653603284219690581449 (by decide +kernel) (by decide +kernel)
theorem unit_contact_member_67137523781653603284219690581449 : 67137523781653603284219690581449 ∈ UnitSupport.primes Bvalue u v delta.natAbs :=
  UnitSupport.member 67137523781653603284219690581449 1 10302077466680798502760108146303464279037614168535450335966201817 _ _ _ _ Primality.prime_67137523781653603284219690581449 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([31, 463, 588836473, 516138985096682683657, 15376867097857158823801, 67137523781653603284219690581449]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact unit_contact_member_31
    · exact unit_contact_member_463
    · exact unit_contact_member_588836473
    · exact unit_contact_member_516138985096682683657
    · exact unit_contact_member_15376867097857158823801
    · exact unit_contact_member_67137523781653603284219690581449
  have hp : (∏ p ∈ ([31, 463, 588836473, 516138985096682683657, 15376867097857158823801, 67137523781653603284219690581449]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([31, 463, 588836473, 516138985096682683657, 15376867097857158823801, 67137523781653603284219690581449]:List ℕ).toFinset Bvalue u v delta.natAbs hs
  simpa only [hp] using hh
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.cusp_partial_log
theorem certified_intrinsic_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hc := cusp_partial_log
  have hb := contact_partial_log
  linarith
theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel
theorem negative_intrinsic_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  · norm_num [u,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.u]
  · norm_num [v,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.v]
  · norm_num [delta,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.delta]
  · norm_num [cuspProduct,ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.cuspProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
theorem actual_fixed_loss : Support.O2 Bvalue delta.natAbs-UnitSupport.O2unit Bvalue u v delta.natAbs ≤ Real.log ((5*7*17*41*97*113:ℕ):ℝ) := by
  rw [← UnitSupport.fixed_log]
  apply UnitSupport.fixed_loss
  rw [← actual_Bvalue]
  exact CoefficientSupport.actual_support_loss u v delta.natAbs ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows.Row7.actual_parameter.1
end ArithCoh.Parshin.IntrinsicDescent.Rows.Row7
