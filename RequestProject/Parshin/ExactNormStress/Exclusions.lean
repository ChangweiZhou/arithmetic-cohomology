import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.ExactNormStress
open scoped Pointwise

/-- Exhausted source A=1, b=10, chunks 31,7,29,37. -/
def divisors0 : Finset ℕ := {1,2,5,10,17,34,53,85,101,106,170,202,265,505,530,901,1010,1717,1802,3434,4505,5353,8585,9010,10706,17170,26765,53530,91001,182002,455005,910010}
theorem divisor_certificate0 : Nat.divisors 910010=divisors0 := by
  have hp0 : Nat.Prime 2 := by norm_num
  have hp1 : Nat.Prime 5 := by norm_num
  have hp2 : Nat.Prime 17 := by norm_num
  have hp3 : Nat.Prime 53 := by norm_num
  have hp4 : Nat.Prime 101 := by norm_num
  rw [show 910010=2*5*17*53*101 by norm_num]
  simp only [Nat.divisors_mul, hp0.divisors, hp1.divisors, hp2.divisors, hp3.divisors, hp4.divisors]
  decide
theorem finite_exclusion0 : ∀ C0 ∈ divisors0, ∀ D0 ∈ divisors0,
    C0*D0 ∣ 910010 → ¬ 29^4 ∣ (C0*31^4)^2+(D0*7^4)^2 := by decide

theorem no_allocation0 (C0 D0 : ℕ) (h : C0*D0 ∣ 910010) :
    ¬ 29^4 ∣ (C0*31^4)^2+(D0*7^4)^2 := by
  have hC : C0 ∈ divisors0 := by
    rw [←divisor_certificate0, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_right C0 D0) h, by norm_num⟩
  have hD : D0 ∈ divisors0 := by
    rw [←divisor_certificate0, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_left D0 C0) h, by norm_num⟩
  exact finite_exclusion0 C0 hC D0 hD h

/-- Exhausted source A=5, b=46, chunks 13,29,89,97. -/
def divisors1 : Finset ℕ := {1,2,5,10,23,46,115,230,2141,4282,10705,19069,21410,38138,49243,95345,98486,190690,246215,438587,492430,877174,2192935,4385870,40826729,81653458,204133645,408267290,939014767,1878029534,4695073835,9390147670}
theorem divisor_certificate1 : Nat.divisors 9390147670=divisors1 := by
  have hp0 : Nat.Prime 2 := by norm_num
  have hp1 : Nat.Prime 5 := by norm_num
  have hp2 : Nat.Prime 23 := by norm_num
  have hp3 : Nat.Prime 2141 := by norm_num
  have hp4 : Nat.Prime 19069 := by norm_num
  rw [show 9390147670=2*5*23*2141*19069 by norm_num]
  simp only [Nat.divisors_mul, hp0.divisors, hp1.divisors, hp2.divisors, hp3.divisors, hp4.divisors]
  decide
theorem finite_exclusion1 : ∀ C0 ∈ divisors1, ∀ D0 ∈ divisors1,
    C0*D0 ∣ 9390147670 → ¬ 89^4 ∣ (C0*13^4)^2+(D0*29^4)^2 := by decide

theorem no_allocation1 (C0 D0 : ℕ) (h : C0*D0 ∣ 9390147670) :
    ¬ 89^4 ∣ (C0*13^4)^2+(D0*29^4)^2 := by
  have hC : C0 ∈ divisors1 := by
    rw [←divisor_certificate1, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_right C0 D0) h, by norm_num⟩
  have hD : D0 ∈ divisors1 := by
    rw [←divisor_certificate1, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_left D0 C0) h, by norm_num⟩
  exact finite_exclusion1 C0 hC D0 hD h

/-- Exhausted source A=22, b=199, chunks 907,911,801037,801061. -/
def divisors2 : Finset ℕ := {1,2,5,10,11,22,55,110,199,398,995,1990,2189,4378,8017,10945,16034,21890,40085,80170,88187,176374,356893,440935,713786,881870,1595383,1784465,3190766,3568930,3925823,7851646,7976915,15953830,17549213,19629115,35098426,39258230,71021707,87746065,142043414,175492130,355108535,710217070,781238777,1562477554,2861211181,3906193885,5722422362,7812387770,14306055905,28612111810,31473322991,62946645982,157366614955,314733229910,569381025019,1138762050038,2846905125095,5693810250190,6263191275209,12526382550418,31315956376045,62631912752090}
theorem divisor_certificate2 : Nat.divisors 62631912752090=divisors2 := by
  have hp0 : Nat.Prime 2 := by norm_num
  have hp1 : Nat.Prime 5 := by norm_num
  have hp2 : Nat.Prime 11 := by norm_num
  have hp3 : Nat.Prime 199 := by norm_num
  have hp4 : Nat.Prime 8017 := by norm_num
  have hp5 : Nat.Prime 356893 := by norm_num
  rw [show 62631912752090=2*5*11*199*8017*356893 by norm_num]
  simp only [Nat.divisors_mul, hp0.divisors, hp1.divisors, hp2.divisors, hp3.divisors, hp4.divisors, hp5.divisors]
  decide
theorem finite_exclusion2 : ∀ C0 ∈ divisors2, ∀ D0 ∈ divisors2,
    C0*D0 ∣ 62631912752090 → ¬ 801037^4 ∣ (C0*907^4)^2+(D0*911^4)^2 := by decide

theorem no_allocation2 (C0 D0 : ℕ) (h : C0*D0 ∣ 62631912752090) :
    ¬ 801037^4 ∣ (C0*907^4)^2+(D0*911^4)^2 := by
  have hC : C0 ∈ divisors2 := by
    rw [←divisor_certificate2, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_right C0 D0) h, by norm_num⟩
  have hD : D0 ∈ divisors2 := by
    rw [←divisor_certificate2, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_left D0 C0) h, by norm_num⟩
  exact finite_exclusion2 C0 hC D0 hD h

/-- Exhausted source A=17, b=166, chunks 701,719,481697,481673. -/
def divisors3 : Finset ℕ := {1,2,5,10,17,34,83,85,166,170,415,830,1411,2822,5569,7055,11138,14110,27845,55690,94673,189346,248293,462227,473365,496586,924454,946730,1241465,2311135,2482930,4220981,4622270,7857859,8441962,15715718,20608319,21104905,39289295,41216638,42209810,78578590,103041595,206083190,350341423,700682846,1382743717,1751707115,2765487434,3503414230,6913718585,13827437170,23506643189,47013286378,114767728511,117533215945,229535457022,235066431890,573838642555,1147677285110,1951051384687,3902102769374,9755256923435,19510513846870}
theorem divisor_certificate3 : Nat.divisors 19510513846870=divisors3 := by
  have hp0 : Nat.Prime 2 := by norm_num
  have hp1 : Nat.Prime 5 := by norm_num
  have hp2 : Nat.Prime 17 := by norm_num
  have hp3 : Nat.Prime 83 := by norm_num
  have hp4 : Nat.Prime 5569 := by norm_num
  have hp5 : Nat.Prime 248293 := by norm_num
  rw [show 19510513846870=2*5*17*83*5569*248293 by norm_num]
  simp only [Nat.divisors_mul, hp0.divisors, hp1.divisors, hp2.divisors, hp3.divisors, hp4.divisors, hp5.divisors]
  decide
theorem finite_exclusion3 : ∀ C0 ∈ divisors3, ∀ D0 ∈ divisors3,
    C0*D0 ∣ 19510513846870 → ¬ 481697^4 ∣ (C0*701^4)^2+(D0*719^4)^2 := by decide

theorem no_allocation3 (C0 D0 : ℕ) (h : C0*D0 ∣ 19510513846870) :
    ¬ 481697^4 ∣ (C0*701^4)^2+(D0*719^4)^2 := by
  have hC : C0 ∈ divisors3 := by
    rw [←divisor_certificate3, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_right C0 D0) h, by norm_num⟩
  have hD : D0 ∈ divisors3 := by
    rw [←divisor_certificate3, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_left D0 C0) h, by norm_num⟩
  exact finite_exclusion3 C0 hC D0 hD h

/-- Exhausted source A=20, b=193, chunks 421,433,166601,166541. -/
def divisors4 : Finset ℕ := {1,2,4,5,10,20,193,386,772,965,1930,3860,37649,75298,150596,188245,335641,376490,671282,752980,1342564,1678205,3356410,6712820,7266257,14532514,29065028,36331285,64778713,72662570,129557426,145325140,259114852,323893565,647787130,1295574260,12636548009,25273096018,50546192036,63182740045,126365480090,252730960180,2438853765737,4877707531474,9755415062948,12194268828685,24388537657370,48777075314740}
theorem divisor_certificate4 : Nat.divisors 48777075314740=divisors4 := by
  have hp0 : Nat.Prime 2 := by norm_num
  have hp1 : Nat.Prime 5 := by norm_num
  have hp2 : Nat.Prime 193 := by norm_num
  have hp3 : Nat.Prime 37649 := by norm_num
  have hp4 : Nat.Prime 335641 := by norm_num
  rw [show 48777075314740=2^2*5*193*37649*335641 by norm_num]
  simp only [Nat.divisors_mul, hp0.divisors_sq, hp1.divisors, hp2.divisors, hp3.divisors, hp4.divisors]
  decide
theorem finite_exclusion4 : ∀ C0 ∈ divisors4, ∀ D0 ∈ divisors4,
    C0*D0 ∣ 48777075314740 → ¬ 166601^4 ∣ (C0*421^4)^2+(D0*433^4)^2 := by decide

theorem no_allocation4 (C0 D0 : ℕ) (h : C0*D0 ∣ 48777075314740) :
    ¬ 166601^4 ∣ (C0*421^4)^2+(D0*433^4)^2 := by
  have hC : C0 ∈ divisors4 := by
    rw [←divisor_certificate4, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_right C0 D0) h, by norm_num⟩
  have hD : D0 ∈ divisors4 := by
    rw [←divisor_certificate4, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_left D0 C0) h, by norm_num⟩
  exact finite_exclusion4 C0 hC D0 hD h

/-- Exhausted source A=178, b=1733, chunks 5347,5333,28366441,28366313. -/
def divisors5 : Finset ℕ := {1,2,5,10,89,178,445,890,1733,3466,8665,17330,154237,308474,771185,1542370,3034973,5412257,6069946,10824514,15174865,27061285,30349730,54122570,270112597,481690873,540225194,963381746,1350562985,2408454365,2701125970,4816908730,5259608209,9379441381,10519216418,18758882762,26298041045,46897206905,52596082090,93794413810,468105130601,834770282909,936210261202,1669540565818,2340525653005,4173851414545,4681051306010,8347702829090,16426053864061,32852107728122,82130269320305,164260538640610,1461918793901429,2923837587802858,7309593969507145,14619187939014290,28466351346417713,56932702692835426,142331756732088565,284663513464177130,2533505269831176457,5067010539662352914,12667526349155882285,25335052698311764570}
theorem divisor_certificate5 : Nat.divisors 25335052698311764570=divisors5 := by
  have hp0 : Nat.Prime 2 := by norm_num
  have hp1 : Nat.Prime 5 := by norm_num
  have hp2 : Nat.Prime 89 := by norm_num
  have hp3 : Nat.Prime 1733 := by norm_num
  have hp4 : Nat.Prime 3034973 := by norm_num
  have hp5 : Nat.Prime 5412257 := by norm_num
  rw [show 25335052698311764570=2*5*89*1733*3034973*5412257 by norm_num]
  simp only [Nat.divisors_mul, hp0.divisors, hp1.divisors, hp2.divisors, hp3.divisors, hp4.divisors, hp5.divisors]
  decide
theorem finite_exclusion5 : ∀ C0 ∈ divisors5, ∀ D0 ∈ divisors5,
    C0*D0 ∣ 25335052698311764570 → ¬ 28366441^4 ∣ (C0*5347^4)^2+(D0*5333^4)^2 := by decide

theorem no_allocation5 (C0 D0 : ℕ) (h : C0*D0 ∣ 25335052698311764570) :
    ¬ 28366441^4 ∣ (C0*5347^4)^2+(D0*5333^4)^2 := by
  have hC : C0 ∈ divisors5 := by
    rw [←divisor_certificate5, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_right C0 D0) h, by norm_num⟩
  have hD : D0 ∈ divisors5 := by
    rw [←divisor_certificate5, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_left D0 C0) h, by norm_num⟩
  exact finite_exclusion5 C0 hC D0 hD h

end ArithCoh.Parshin.ExactNormStress
#print axioms ArithCoh.Parshin.ExactNormStress.divisor_certificate0
#print axioms ArithCoh.Parshin.ExactNormStress.finite_exclusion0
#print axioms ArithCoh.Parshin.ExactNormStress.no_allocation0
#print axioms ArithCoh.Parshin.ExactNormStress.divisor_certificate1
#print axioms ArithCoh.Parshin.ExactNormStress.finite_exclusion1
#print axioms ArithCoh.Parshin.ExactNormStress.no_allocation1
#print axioms ArithCoh.Parshin.ExactNormStress.divisor_certificate2
#print axioms ArithCoh.Parshin.ExactNormStress.finite_exclusion2
#print axioms ArithCoh.Parshin.ExactNormStress.no_allocation2
#print axioms ArithCoh.Parshin.ExactNormStress.divisor_certificate3
#print axioms ArithCoh.Parshin.ExactNormStress.finite_exclusion3
#print axioms ArithCoh.Parshin.ExactNormStress.no_allocation3
#print axioms ArithCoh.Parshin.ExactNormStress.divisor_certificate4
#print axioms ArithCoh.Parshin.ExactNormStress.finite_exclusion4
#print axioms ArithCoh.Parshin.ExactNormStress.no_allocation4
#print axioms ArithCoh.Parshin.ExactNormStress.divisor_certificate5
#print axioms ArithCoh.Parshin.ExactNormStress.finite_exclusion5
#print axioms ArithCoh.Parshin.ExactNormStress.no_allocation5
