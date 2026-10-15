import RequestProject.Parshin.ModularPacketPowerStress.Supports
import RequestProject.Parshin.ModularPacketPowerStress.Budget
import RequestProject.Parshin.ModularPacketPowerStress.Primality
import RequestProject.Parshin.ModularPacketPowerStress.Local.RowControl31
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.ModularPacketPowerStress.Rows.Small10
open ArithCoh.Parshin.AbsoluteBudgetCorestriction ArithCoh.Parshin.IntrinsicDescent
def s : ℕ := 29671303
def t : ℕ := 13896363
def u : ℕ := 193108904627769
def v : ℕ := 880386221717809
def delta : ℤ := -4924272350640452208387701649884590451401494915311
def Bvalue : ℕ := 5849946242365160915132604945219548905648295803713935300537051824271712216159468165023519981658136284164856649641264329655251947033904116105452474628148704433254242809001646012969459289616366752241349478127298971050650656789818497062354812802092732638709404198109616313793734990217
def cuspProduct : ℕ := 20861531
def oddProduct : ℕ := 20861531
def contactProduct : ℕ := 281
theorem actual_parameter : Nat.Coprime u v ∧ u=t^2 ∧ v=s^2 ∧ delta=(v:ℤ)^4-432*(u:ℤ)^4 ∧ 0<u ∧ 0<v ∧ delta ≠ 0 := by decide +kernel
theorem actual_contact_polynomial : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem orbit_residues : (v:ZMod 5)=u ∧ (v:ZMod 19)=u ∧ (u:ZMod 5) ≠ 0 ∧ (u:ZMod 19) ≠ 0 := by decide +kernel
theorem zero_odd_denominator : Supports.Vodd v=0 := by
  have h : v=s^(2*1) := by decide +kernel
  rw [h]
  exact Supports.even_power_Vodd _ _ (by decide +kernel)
theorem cusp_order_2579 : padicValNat 2579 delta.natAbs=1 := Support.exact_padic_order 2579 1 1909372761008318033496588464476382493757849909 _ Primality.prime_2579 (by decide +kernel) (by decide +kernel)
theorem cusp_member_2579 : 2579 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 2579 1 1909372761008318033496588464476382493757849909 _ Primality.prime_2579 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odd_cusp_member_2579 : 2579 ∈ Supports.oddCusp delta.natAbs := Supports.odd_cusp_member 2579 1 1909372761008318033496588464476382493757849909 _ Primality.prime_2579 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_order_8089 : padicValNat 8089 delta.natAbs=1 := Support.exact_padic_order 8089 1 608761571348801113659006261575545858746630599 _ Primality.prime_8089 (by decide +kernel) (by decide +kernel)
theorem cusp_member_8089 : 8089 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 8089 1 608761571348801113659006261575545858746630599 _ Primality.prime_8089 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odd_cusp_member_8089 : 8089 ∈ Supports.oddCusp delta.natAbs := Supports.odd_cusp_member 8089 1 608761571348801113659006261575545858746630599 _ Primality.prime_8089 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_order_281 : padicValNat 281 Bvalue=1 := Support.exact_padic_order 281 1 20818314029769255925738807634233270126862262646668808898708369481393993651813053968055231251452442292401625087691332134004455327522790448773852222875974037129018657683279879049713378254862515132531492804723483882742529027721774010898059832035917198002524570100034221757273078257 _ Primality.prime_281 (by decide +kernel) (by decide +kernel)
theorem contact_member_281 : 281 ∈ UnitSupport.primes Bvalue u v delta.natAbs := UnitSupport.member 281 1 20818314029769255925738807634233270126862262646668808898708369481393993651813053968055231251452442292401625087691332134004455327522790448773852222875974037129018657683279879049713378254862515132531492804723483882742529027721774010898059832035917198002524570100034221757273078257 _ _ _ _ Primality.prime_281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := by
  have hs : ([2579,8089]:List ℕ).toFinset ⊆ Support.cuspPrimes delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact cusp_member_2579
    · exact cusp_member_8089
  have hp : (∏ p ∈ ([2579,8089]:List ℕ).toFinset,p)=cuspProduct := by decide +kernel
  have hh := Support.certified_cusp_log ([2579,8089]:List ℕ).toFinset delta.natAbs hs
  simpa only [hp] using hh
theorem odd_partial_log : Real.log (oddProduct:ℝ) ≤ Supports.Aodd delta.natAbs := by
  have hs : ([2579,8089]:List ℕ).toFinset ⊆ Supports.oddCusp delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact odd_cusp_member_2579
    · exact odd_cusp_member_8089
  have hp : (∏ p ∈ ([2579,8089]:List ℕ).toFinset,p^(Nat.gcd 3 (padicValNat p delta.natAbs)))=oddProduct := by
    simp only [List.toFinset_cons,List.toFinset_nil,Finset.prod_insert,Finset.prod_empty]
    norm_num [cusp_order_2579,cusp_order_8089,oddProduct]
  have hh := Supports.odd_cusp_partial_log ([2579,8089]:List ℕ).toFinset delta.natAbs hs
  simpa only [hp] using hh
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([281]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact contact_member_281
  have hp : (∏ p ∈ ([281]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([281]:List ℕ).toFinset Bvalue u v delta.natAbs hs
  simpa only [hp] using hh
theorem certified_partial_cost (d : ℝ)
    (hfull : (2/3)*Support.C3 delta.natAbs+Supports.Aodd delta.natAbs/24+
      Supports.Vodd v/12+UnitSupport.O2unit Bvalue u v delta.natAbs/24 ≤ d) :
    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (oddProduct:ℝ)/24+Real.log (contactProduct:ℝ)/24 ≤ d := by
  rw [zero_odd_denominator] at hfull
  have hc := cusp_partial_log
  have ha := odd_partial_log
  have ho := contact_partial_log
  linarith
theorem relative_main_sign : (abs delta)^5*(v:ℤ)^2 < (u:ℤ)^20 := by decide +kernel
theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(oddProduct:ℤ)^9*(contactProduct:ℤ)^9 := by decide +kernel
theorem negative_real_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-
      2*Real.log (cuspProduct:ℝ)-Real.log (oddProduct:ℝ)/8-Real.log (contactProduct:ℝ)/8 < 0 := by
  apply Budget.costed_main_negative
  · norm_num [u]
  · norm_num [v]
  · norm_num [delta]
  · norm_num [cuspProduct]
  · norm_num [oddProduct]
  · norm_num [contactProduct]
  · exact_mod_cast exact_costed_main_sign
end ArithCoh.Parshin.ModularPacketPowerStress.Rows.Small10
