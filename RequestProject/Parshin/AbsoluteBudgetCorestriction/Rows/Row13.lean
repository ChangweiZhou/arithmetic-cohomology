import RequestProject.Parshin.AbsoluteBudgetCorestriction.Primes.Part09
import RequestProject.Parshin.AbsoluteBudgetCorestriction.CertifiedSupport
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows

namespace Row13
def u : ℕ := 7299991
def v : ℕ := 33280762
def delta : ℤ := -60856099848446419616
def cuspProduct : ℕ := 1901753120263950613
def contactProduct : ℕ := 468037783

theorem actual_parameter : Nat.Coprime u v ∧ 0<u ∧ u%5 ≠ 0 ∧ u%19 ≠ 0 ∧ v%5=(2*u)%5 ∧ v%19=u%19 ∧ (v:ℤ)^4-432*(u:ℤ)^4=delta ∧ delta ≠ 0 := by decide +kernel

theorem supplied_factor_product_0 : (60856099848446419616:ℕ)=2^5*11^1*859559^1*201134124937^1 := by decide +kernel

theorem supplied_factor_product_2 : (190056048273900869146491808228565776:ℕ)=2^4*11878503017118804321655738014285361^1 := by decide +kernel

theorem supplied_factor_product_3 : (10303030746502238263869110948469553939660800384:ℕ)=2^7*3^1*31^1*865509975344610069209434723493746130683871^1 := by decide +kernel

theorem supplied_factor_product_4 : (74244728365435026861931133843431769834805828233398737699954907392:ℕ)=2^8*3^2*15097993^1*2134341595214973817155833534930440025425971566306961161^1 := by decide +kernel

theorem actual_contact_factor_2 : 13783175*(v:ℤ)^4-79509600*(v:ℤ)^2*(u:ℤ)^2-4368681216*(u:ℤ)^4=(-190056048273900869146491808228565776:ℤ) := by decide +kernel

theorem actual_contact_factor_3 : 1649*(v:ℤ)^6+73024*(v:ℤ)^4*(u:ℤ)^2-5136048*(v:ℤ)^2*(u:ℤ)^4+60466176*(u:ℤ)^6=(10303030746502238263869110948469553939660800384:ℤ) := by decide +kernel

theorem actual_contact_factor_4 : 5035825*(v:ℤ)^8-314015840*(v:ℤ)^6*(u:ℤ)^2+7264941568*(v:ℤ)^4*(u:ℤ)^4-73569669120*(v:ℤ)^2*(u:ℤ)^6+279595597824*(u:ℤ)^8=(74244728365435026861931133843431769834805828233398737699954907392:ℤ) := by decide +kernel

theorem cusp_prime_11 : Nat.Prime 11 ∧ (5:ℕ) ≤ 11 ∧ 1%3 ≠ (0:ℕ) ∧ (60856099848446419616:ℕ)=11^1*5532372713495129056 ∧ 5532372713495129056%11 ≠ (0:ℕ) := by
  exact ⟨Primality.prime_11,by decide +kernel⟩

theorem cusp_prime_859559 : Nat.Prime 859559 ∧ (5:ℕ) ≤ 859559 ∧ 1%3 ≠ (0:ℕ) ∧ (60856099848446419616:ℕ)=859559^1*70799211977824 ∧ 70799211977824%859559 ≠ (0:ℕ) := by
  exact ⟨Primality.prime_859559,by decide +kernel⟩

theorem cusp_prime_201134124937 : Nat.Prime 201134124937 ∧ (5:ℕ) ≤ 201134124937 ∧ 1%3 ≠ (0:ℕ) ∧ (60856099848446419616:ℕ)=201134124937^1*302564768 ∧ 302564768%201134124937 ≠ (0:ℕ) := by
  exact ⟨Primality.prime_201134124937,by decide +kernel⟩

theorem contact_prime_31 : Nat.Prime 31 ∧ (5:ℕ) ≤ 31 ∧ 1%2=(1:ℕ) ∧ (145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728:ℕ)=31^1*4689760016741715903777446831761726148927253145218217343656135212895997432532090817535916117735071573976127019062589087162860380969956972482265088 ∧ 4689760016741715903777446831761726148927253145218217343656135212895997432532090817535916117735071573976127019062589087162860380969956972482265088%31 ≠ (0:ℕ) ∧ (60856099848446419616:ℕ)%31 ≠ 0 := by
  exact ⟨Primality.prime_31,by decide +kernel⟩

theorem contact_prime_15097993 : Nat.Prime 15097993 ∧ (5:ℕ) ≤ 15097993 ∧ 1%2=(1:ℕ) ∧ (145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728:ℕ)=15097993^1*9629264003433647970104427243052338851709948964856768555485500066119776344345557409094930673884086367854319285413648138666422206585250512896 ∧ 9629264003433647970104427243052338851709948964856768555485500066119776344345557409094930673884086367854319285413648138666422206585250512896%15097993 ≠ (0:ℕ) ∧ (60856099848446419616:ℕ)%15097993 ≠ 0 := by
  exact ⟨Primality.prime_15097993,by decide +kernel⟩

theorem cusp_order_11 : padicValNat 11 delta.natAbs=1 :=
  Support.exact_padic_order 11 1 5532372713495129056 _ Primality.prime_11 (by decide +kernel) (by decide +kernel)

theorem cusp_member_11 : 11 ∈ Support.cuspPrimes delta.natAbs :=
  Support.cusp_certificate_member 11 1 5532372713495129056 _ Primality.prime_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cusp_order_859559 : padicValNat 859559 delta.natAbs=1 :=
  Support.exact_padic_order 859559 1 70799211977824 _ Primality.prime_859559 (by decide +kernel) (by decide +kernel)

theorem cusp_member_859559 : 859559 ∈ Support.cuspPrimes delta.natAbs :=
  Support.cusp_certificate_member 859559 1 70799211977824 _ Primality.prime_859559 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cusp_order_201134124937 : padicValNat 201134124937 delta.natAbs=1 :=
  Support.exact_padic_order 201134124937 1 302564768 _ Primality.prime_201134124937 (by decide +kernel) (by decide +kernel)

theorem cusp_member_201134124937 : 201134124937 ∈ Support.cuspPrimes delta.natAbs :=
  Support.cusp_certificate_member 201134124937 1 302564768 _ Primality.prime_201134124937 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem contact_order_31 : padicValNat 31 145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728=1 :=
  Support.exact_padic_order 31 1 4689760016741715903777446831761726148927253145218217343656135212895997432532090817535916117735071573976127019062589087162860380969956972482265088 _ Primality.prime_31 (by decide +kernel) (by decide +kernel)

theorem contact_member_31 : 31 ∈ Support.contactPrimes 145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728 delta.natAbs :=
  Support.contact_certificate_member 31 1 4689760016741715903777446831761726148927253145218217343656135212895997432532090817535916117735071573976127019062589087162860380969956972482265088 _ _ Primality.prime_31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem contact_order_15097993 : padicValNat 15097993 145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728=1 :=
  Support.exact_padic_order 15097993 1 9629264003433647970104427243052338851709948964856768555485500066119776344345557409094930673884086367854319285413648138666422206585250512896 _ Primality.prime_15097993 (by decide +kernel) (by decide +kernel)

theorem contact_member_15097993 : 15097993 ∈ Support.contactPrimes 145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728 delta.natAbs :=
  Support.contact_certificate_member 15097993 1 9629264003433647970104427243052338851709948964856768555485500066119776344345557409094930673884086367854319285413648138666422206585250512896 _ _ Primality.prime_15097993 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := by
  have hs : ([11, 859559, 201134124937]:List ℕ).toFinset ⊆ Support.cuspPrimes delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact cusp_member_11
    · exact cusp_member_859559
    · exact cusp_member_201134124937
  have hprod : (∏ p ∈ ([11, 859559, 201134124937]:List ℕ).toFinset, p)=cuspProduct := by decide +kernel
  have hh := Support.certified_cusp_log ([11, 859559, 201134124937]:List ℕ).toFinset delta.natAbs hs
  simpa only [hprod] using hh

theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ Support.O2 145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728 delta.natAbs := by
  have hs : ([31, 15097993]:List ℕ).toFinset ⊆ Support.contactPrimes 145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728 delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact contact_member_31
    · exact contact_member_15097993
  have hprod : (∏ p ∈ ([31, 15097993]:List ℕ).toFinset, p)=contactProduct := by decide +kernel
  have hh := Support.certified_contact_log ([31, 15097993]:List ℕ).toFinset 145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728 delta.natAbs hs
  simpa only [hprod] using hh

theorem certified_field_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+Support.O2 145382560518993193017100851784613510616744847501764737653340191599775920408494815343613399649787218793259937590940261702048671810068666146950217728 delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hC := cusp_partial_log
  have hB := contact_partial_log
  linarith

theorem certified_supports : ([11, 859559, 201134124937]:List ℕ).Nodup ∧ ([31, 15097993]:List ℕ).Nodup ∧ ([11, 859559, 201134124937]:List ℕ).prod=cuspProduct ∧ ([31, 15097993]:List ℕ).prod=contactProduct := by decide +kernel

theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel

theorem negative_costed_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  all_goals norm_num [u,v,delta,cuspProduct,contactProduct]

end Row13
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows
