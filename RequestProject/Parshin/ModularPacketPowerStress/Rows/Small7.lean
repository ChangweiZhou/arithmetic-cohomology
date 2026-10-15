import RequestProject.Parshin.ModularPacketPowerStress.Supports
import RequestProject.Parshin.ModularPacketPowerStress.Budget
import RequestProject.Parshin.ModularPacketPowerStress.Primality
import RequestProject.Parshin.ModularPacketPowerStress.Local.RowControl31
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.ModularPacketPowerStress.Rows.Small7
open ArithCoh.Parshin.AbsoluteBudgetCorestriction ArithCoh.Parshin.IntrinsicDescent
def s : ℕ := 1386431
def t : ℕ := 649326
def u : ℕ := 421624254276
def v : ℕ := 1922190917761
def delta : ℤ := -234367255216500049289087641242340647316991
def Bvalue : ℕ := 7436550420012495506791796363406291367346824185257348230578311006703723274844485115997623060730519921784933243763928477105365108250375773986992851496583126515635811444917431434659926335651602340982283119793082183163318773105382400537
def cuspProduct : ℕ := 1702391
def oddProduct : ℕ := 74017
def contactProduct : ℕ := 281
theorem actual_parameter : Nat.Coprime u v ∧ u=t^2 ∧ v=s^2 ∧ delta=(v:ℤ)^4-432*(u:ℤ)^4 ∧ 0<u ∧ 0<v ∧ delta ≠ 0 := by decide +kernel
theorem actual_contact_polynomial : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem orbit_residues : (v:ZMod 5)=u ∧ (v:ZMod 19)=u ∧ (u:ZMod 5) ≠ 0 ∧ (u:ZMod 19) ≠ 0 := by decide +kernel
theorem zero_odd_denominator : Supports.Vodd v=0 := by
  have h : v=s^(2*1) := by decide +kernel
  rw [h]
  exact Supports.even_power_Vodd _ _ (by decide +kernel)
theorem cusp_order_23 : padicValNat 23 delta.natAbs=1 := Support.exact_padic_order 23 1 10189880661586958664742940923580028144217 _ Primality.prime_23 (by decide +kernel) (by decide +kernel)
theorem cusp_member_23 : 23 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 23 1 10189880661586958664742940923580028144217 _ Primality.prime_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_order_74017 : padicValNat 74017 delta.natAbs=1 := Support.exact_padic_order 74017 1 3166397654815786228691890258215553823 _ Primality.prime_74017 (by decide +kernel) (by decide +kernel)
theorem cusp_member_74017 : 74017 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 74017 1 3166397654815786228691890258215553823 _ Primality.prime_74017 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odd_cusp_member_74017 : 74017 ∈ Supports.oddCusp delta.natAbs := Supports.odd_cusp_member 74017 1 3166397654815786228691890258215553823 _ Primality.prime_74017 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_order_281 : padicValNat 281 Bvalue=1 := Support.exact_padic_order 281 1 26464592242037350557977923001445876752123929484901595126613206429550616636457242405685491319325693671832502646846720559093826008008454711697483457283213973365251998024617193717650983400895381996378231743035879655385476060873246977 _ Primality.prime_281 (by decide +kernel) (by decide +kernel)
theorem contact_member_281 : 281 ∈ UnitSupport.primes Bvalue u v delta.natAbs := UnitSupport.member 281 1 26464592242037350557977923001445876752123929484901595126613206429550616636457242405685491319325693671832502646846720559093826008008454711697483457283213973365251998024617193717650983400895381996378231743035879655385476060873246977 _ _ _ _ Primality.prime_281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := by
  have hs : ([23,74017]:List ℕ).toFinset ⊆ Support.cuspPrimes delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact cusp_member_23
    · exact cusp_member_74017
  have hp : (∏ p ∈ ([23,74017]:List ℕ).toFinset,p)=cuspProduct := by decide +kernel
  have hh := Support.certified_cusp_log ([23,74017]:List ℕ).toFinset delta.natAbs hs
  simpa only [hp] using hh
theorem odd_partial_log : Real.log (oddProduct:ℝ) ≤ Supports.Aodd delta.natAbs := by
  have hs : ([74017]:List ℕ).toFinset ⊆ Supports.oddCusp delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact odd_cusp_member_74017
  have hp : (∏ p ∈ ([74017]:List ℕ).toFinset,p^(Nat.gcd 3 (padicValNat p delta.natAbs)))=oddProduct := by
    simp only [List.toFinset_cons,List.toFinset_nil,Finset.prod_insert,Finset.prod_empty]
    norm_num [cusp_order_74017,oddProduct]
  have hh := Supports.odd_cusp_partial_log ([74017]:List ℕ).toFinset delta.natAbs hs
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
end ArithCoh.Parshin.ModularPacketPowerStress.Rows.Small7
