import RequestProject.Parshin.AbsoluteBudgetCorestriction.Primes.Part09
import RequestProject.Parshin.AbsoluteBudgetCorestriction.CertifiedSupport
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows

namespace Row20
def u : ℕ := 12819628558
def v : ℕ := 58444867531
def delta : ℤ := 41778916730765612931091249
def cuspProduct : ℕ := 41778916730765612931091249
def contactProduct : ℕ := 1

theorem actual_parameter : Nat.Coprime u v ∧ 0<u ∧ u%5 ≠ 0 ∧ u%19 ≠ 0 ∧ v%5=(2*u)%5 ∧ v%19=u%19 ∧ (v:ℤ)^4-432*(u:ℤ)^4=delta ∧ delta ≠ 0 := by decide +kernel

theorem supplied_factor_product_0 : (41778916730765612931091249:ℕ)=2312341^1*18067800869666546989^1 := by decide +kernel

theorem actual_contact_factor_2 : 13783175*(v:ℤ)^4-79509600*(v:ℤ)^2*(u:ℤ)^2-4368681216*(u:ℤ)^4=(-1807565993724669236022979456423109693806810536361:ℤ) := by decide +kernel

theorem actual_contact_factor_3 : 1649*(v:ℤ)^6+73024*(v:ℤ)^4*(u:ℤ)^2-5136048*(v:ℤ)^2*(u:ℤ)^4+60466176*(u:ℤ)^6=(302192512359734691632579245902130240541503822472725109903011254681:ℤ) := by decide +kernel

theorem actual_contact_factor_4 : 5035825*(v:ℤ)^8-314015840*(v:ℤ)^6*(u:ℤ)^2+7264941568*(v:ℤ)^4*(u:ℤ)^4-73569669120*(v:ℤ)^2*(u:ℤ)^6+279595597824*(u:ℤ)^8=(6715688760489580947937605506633586728629657285730073862880060233064796080208186180063504657:ℤ) := by decide +kernel

theorem cusp_prime_2312341 : Nat.Prime 2312341 ∧ (5:ℕ) ≤ 2312341 ∧ 1%3 ≠ (0:ℕ) ∧ (41778916730765612931091249:ℕ)=2312341^1*18067800869666546989 ∧ 18067800869666546989%2312341 ≠ (0:ℕ) := by
  exact ⟨Primality.prime_2312341,by decide +kernel⟩

theorem cusp_prime_18067800869666546989 : Nat.Prime 18067800869666546989 ∧ (5:ℕ) ≤ 18067800869666546989 ∧ 1%3 ≠ (0:ℕ) ∧ (41778916730765612931091249:ℕ)=18067800869666546989^1*2312341 ∧ 2312341%18067800869666546989 ≠ (0:ℕ) := by
  exact ⟨Primality.prime_18067800869666546989,by decide +kernel⟩

theorem cusp_order_2312341 : padicValNat 2312341 delta.natAbs=1 :=
  Support.exact_padic_order 2312341 1 18067800869666546989 _ Primality.prime_2312341 (by decide +kernel) (by decide +kernel)

theorem cusp_member_2312341 : 2312341 ∈ Support.cuspPrimes delta.natAbs :=
  Support.cusp_certificate_member 2312341 1 18067800869666546989 _ Primality.prime_2312341 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cusp_order_18067800869666546989 : padicValNat 18067800869666546989 delta.natAbs=1 :=
  Support.exact_padic_order 18067800869666546989 1 2312341 _ Primality.prime_18067800869666546989 (by decide +kernel) (by decide +kernel)

theorem cusp_member_18067800869666546989 : 18067800869666546989 ∈ Support.cuspPrimes delta.natAbs :=
  Support.cusp_certificate_member 18067800869666546989 1 2312341 _ Primality.prime_18067800869666546989 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := by
  have hs : ([2312341, 18067800869666546989]:List ℕ).toFinset ⊆ Support.cuspPrimes delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact cusp_member_2312341
    · exact cusp_member_18067800869666546989
  have hprod : (∏ p ∈ ([2312341, 18067800869666546989]:List ℕ).toFinset, p)=cuspProduct := by decide +kernel
  have hh := Support.certified_cusp_log ([2312341, 18067800869666546989]:List ℕ).toFinset delta.natAbs hs
  simpa only [hprod] using hh

theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ Support.O2 3668330206907098269811266720487142056381280628695304117728375228947046260284147028247263048436768316851511915930500858021133449376411855696400423204669715037084895527443600656602178024792781676852271851537 delta.natAbs := by
  have hs : ([]:List ℕ).toFinset ⊆ Support.contactPrimes 3668330206907098269811266720487142056381280628695304117728375228947046260284147028247263048436768316851511915930500858021133449376411855696400423204669715037084895527443600656602178024792781676852271851537 delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    all_goals exact hp.elim
  have hprod : (∏ p ∈ ([]:List ℕ).toFinset, p)=contactProduct := by decide +kernel
  have hh := Support.certified_contact_log ([]:List ℕ).toFinset 3668330206907098269811266720487142056381280628695304117728375228947046260284147028247263048436768316851511915930500858021133449376411855696400423204669715037084895527443600656602178024792781676852271851537 delta.natAbs hs
  simpa only [hprod] using hh

theorem certified_field_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+Support.O2 3668330206907098269811266720487142056381280628695304117728375228947046260284147028247263048436768316851511915930500858021133449376411855696400423204669715037084895527443600656602178024792781676852271851537 delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by
  have hC := cusp_partial_log
  have hB := contact_partial_log
  linarith

theorem certified_supports : ([2312341, 18067800869666546989]:List ℕ).Nodup ∧ ([]:List ℕ).Nodup ∧ ([2312341, 18067800869666546989]:List ℕ).prod=cuspProduct ∧ ([]:List ℕ).prod=contactProduct := by decide +kernel

theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel

theorem negative_costed_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Logarithm.costed_main_negative
  all_goals norm_num [u,v,delta,cuspProduct,contactProduct]

end Row20
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows
