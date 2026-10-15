import RequestProject.Parshin.ModularPacketPowerStress.Supports
import RequestProject.Parshin.ModularPacketPowerStress.Budget
import RequestProject.Parshin.ModularPacketPowerStress.Primality
import RequestProject.Parshin.ModularPacketPowerStress.Local.RowControl31
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.ModularPacketPowerStress.Rows.Small9
open ArithCoh.Parshin.AbsoluteBudgetCorestriction ArithCoh.Parshin.IntrinsicDescent
def s : ℕ := 2625088
def t : ℕ := 1229443
def u : ℕ := 1511530090249
def v : ℕ := 6891087007744
def delta : ℤ := -9555566854842974739001737708625046425993136
def Bvalue : ℕ := 71156232004796029536587532339804932607400542651382666170937062309468899275579724519155262574567511823667916030252172969087411161896438567875653962388412961680851508955946635730175338254810705078451310673396711343885879559917217728959099174912
def cuspProduct : ℕ := 225468352589077
def oddProduct : ℕ := 754074757823
def contactProduct : ℕ := 137
theorem actual_parameter : Nat.Coprime u v ∧ u=t^2 ∧ v=s^2 ∧ delta=(v:ℤ)^4-432*(u:ℤ)^4 ∧ 0<u ∧ 0<v ∧ delta ≠ 0 := by decide +kernel
theorem actual_contact_polynomial : (CoefficientSupport.Bhom (v:ℤ) (u:ℤ):ℤ).natAbs=Bvalue := by decide +kernel
theorem orbit_residues : (v:ZMod 5)=u ∧ (v:ZMod 19)=u ∧ (u:ZMod 5) ≠ 0 ∧ (u:ZMod 19) ≠ 0 := by decide +kernel
theorem zero_odd_denominator : Supports.Vodd v=0 := by
  have h : v=s^(2*1) := by decide +kernel
  rw [h]
  exact Supports.even_power_Vodd _ _ (by decide +kernel)
theorem cusp_order_13 : padicValNat 13 delta.natAbs=1 := Support.exact_padic_order 13 1 735043604218690364538595208355772801999472 _ Primality.prime_13 (by decide +kernel) (by decide +kernel)
theorem cusp_member_13 : 13 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 13 1 735043604218690364538595208355772801999472 _ Primality.prime_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_order_23 : padicValNat 23 delta.natAbs=1 := Support.exact_padic_order 23 1 415459428471433684304423378635871583738832 _ Primality.prime_23 (by decide +kernel) (by decide +kernel)
theorem cusp_member_23 : 23 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 23 1 415459428471433684304423378635871583738832 _ Primality.prime_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_order_181 : padicValNat 181 delta.natAbs=1 := Support.exact_padic_order 181 1 52793187043331352149180871318370422243056 _ Primality.prime_181 (by decide +kernel) (by decide +kernel)
theorem cusp_member_181 : 181 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 181 1 52793187043331352149180871318370422243056 _ Primality.prime_181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odd_cusp_member_181 : 181 ∈ Supports.oddCusp delta.natAbs := Supports.odd_cusp_member 181 1 52793187043331352149180871318370422243056 _ Primality.prime_181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_order_1213 : padicValNat 1213 delta.natAbs=1 := Support.exact_padic_order 1213 1 7877631372500391375928885167868958306672 _ Primality.prime_1213 (by decide +kernel) (by decide +kernel)
theorem cusp_member_1213 : 1213 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 1213 1 7877631372500391375928885167868958306672 _ Primality.prime_1213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odd_cusp_member_1213 : 1213 ∈ Supports.oddCusp delta.natAbs := Supports.odd_cusp_member 1213 1 7877631372500391375928885167868958306672 _ Primality.prime_1213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_order_1283 : padicValNat 1283 delta.natAbs=1 := Support.exact_padic_order 1283 1 7447830752021024738115150201578368219792 _ Primality.prime_1283 (by decide +kernel) (by decide +kernel)
theorem cusp_member_1283 : 1283 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 1283 1 7447830752021024738115150201578368219792 _ Primality.prime_1283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odd_cusp_member_1283 : 1283 ∈ Supports.oddCusp delta.natAbs := Supports.odd_cusp_member 1283 1 7447830752021024738115150201578368219792 _ Primality.prime_1283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_order_2677 : padicValNat 2677 delta.natAbs=1 := Support.exact_padic_order 2677 1 3569505735839736548002143335310065904368 _ Primality.prime_2677 (by decide +kernel) (by decide +kernel)
theorem cusp_member_2677 : 2677 ∈ Support.cuspPrimes delta.natAbs := Support.cusp_certificate_member 2677 1 3569505735839736548002143335310065904368 _ Primality.prime_2677 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odd_cusp_member_2677 : 2677 ∈ Supports.oddCusp delta.natAbs := Supports.odd_cusp_member 2677 1 3569505735839736548002143335310065904368 _ Primality.prime_2677 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem contact_order_137 : padicValNat 137 Bvalue=1 := Support.exact_padic_order 137 1 519388554779533062310857900290546953338690092345858877160124542404882476464085580431790237770565779734802306790161846489689132568587142831209153010134401180152200795298880552775002469013216825390155552360559936816685252262169472474154008576 _ Primality.prime_137 (by decide +kernel) (by decide +kernel)
theorem contact_member_137 : 137 ∈ UnitSupport.primes Bvalue u v delta.natAbs := UnitSupport.member 137 1 519388554779533062310857900290546953338690092345858877160124542404882476464085580431790237770565779734802306790161846489689132568587142831209153010134401180152200795298880552775002469013216825390155552360559936816685252262169472474154008576 _ _ _ _ Primality.prime_137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem cusp_partial_log : Real.log (cuspProduct:ℝ) ≤ Support.C3 delta.natAbs := by
  have hs : ([13,23,181,1213,1283,2677]:List ℕ).toFinset ⊆ Support.cuspPrimes delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cusp_member_13
    · exact cusp_member_23
    · exact cusp_member_181
    · exact cusp_member_1213
    · exact cusp_member_1283
    · exact cusp_member_2677
  have hp : (∏ p ∈ ([13,23,181,1213,1283,2677]:List ℕ).toFinset,p)=cuspProduct := by decide +kernel
  have hh := Support.certified_cusp_log ([13,23,181,1213,1283,2677]:List ℕ).toFinset delta.natAbs hs
  simpa only [hp] using hh
theorem odd_partial_log : Real.log (oddProduct:ℝ) ≤ Supports.Aodd delta.natAbs := by
  have hs : ([181,1213,1283,2677]:List ℕ).toFinset ⊆ Supports.oddCusp delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact odd_cusp_member_181
    · exact odd_cusp_member_1213
    · exact odd_cusp_member_1283
    · exact odd_cusp_member_2677
  have hp : (∏ p ∈ ([181,1213,1283,2677]:List ℕ).toFinset,p^(Nat.gcd 3 (padicValNat p delta.natAbs)))=oddProduct := by
    simp only [List.toFinset_cons,List.toFinset_nil,Finset.prod_insert,Finset.prod_empty]
    norm_num [cusp_order_181,cusp_order_1213,cusp_order_1283,cusp_order_2677,oddProduct]
  have hh := Supports.odd_cusp_partial_log ([181,1213,1283,2677]:List ℕ).toFinset delta.natAbs hs
  simpa only [hp] using hh
theorem contact_partial_log : Real.log (contactProduct:ℝ) ≤ UnitSupport.O2unit Bvalue u v delta.natAbs := by
  have hs : ([137]:List ℕ).toFinset ⊆ UnitSupport.primes Bvalue u v delta.natAbs := by
    intro p hp
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact contact_member_137
  have hp : (∏ p ∈ ([137]:List ℕ).toFinset,p)=contactProduct := by decide +kernel
  have hh := UnitSupport.partial_log ([137]:List ℕ).toFinset Bvalue u v delta.natAbs hs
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
end ArithCoh.Parshin.ModularPacketPowerStress.Rows.Small9
