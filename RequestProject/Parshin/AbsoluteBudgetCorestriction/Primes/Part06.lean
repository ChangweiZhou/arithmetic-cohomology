import RequestProject.Parshin.AbsoluteBudgetCorestriction.Primes.Part05
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality

theorem prime_44203 : Nat.Prime 44203 := by
  have hmain : (5:ZMod 44203)^44202=1 := (residue_even 44203 5 22101 44202 1 (residue_odd 44203 5 11050 11270 44202 (residue_even 44203 5 5525 9722 11270 (residue_odd 44203 5 2762 38592 9722 (residue_even 44203 5 1381 37433 38592 (residue_odd 44203 5 690 207 37433 (residue_even 44203 5 345 21823 207 (residue_odd 44203 5 172 33786 21823 (residue_even 44203 5 86 35881 33786 (residue_even 44203 5 43 25019 35881 (residue_odd 44203 5 21 42665 25019 (residue_odd 44203 5 10 40965 42665 (residue_even 44203 5 5 3125 40965 (residue_odd 44203 5 2 25 3125 (residue_even 44203 5 1 5 25 (residue_odd 44203 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (5:ZMod 44203)^22101=(44202:ZMod 44203) := (residue_odd 44203 5 11050 11270 44202 (residue_even 44203 5 5525 9722 11270 (residue_odd 44203 5 2762 38592 9722 (residue_even 44203 5 1381 37433 38592 (residue_odd 44203 5 690 207 37433 (residue_even 44203 5 345 21823 207 (residue_odd 44203 5 172 33786 21823 (residue_even 44203 5 86 35881 33786 (residue_even 44203 5 43 25019 35881 (residue_odd 44203 5 21 42665 25019 (residue_odd 44203 5 10 40965 42665 (residue_even 44203 5 5 3125 40965 (residue_odd 44203 5 2 25 3125 (residue_even 44203 5 1 5 25 (residue_odd 44203 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (5:ZMod 44203)^14734=(39858:ZMod 44203) := (residue_even 44203 5 7367 39859 39858 (residue_odd 44203 5 3683 35429 39859 (residue_odd 44203 5 1841 23259 35429 (residue_odd 44203 5 920 8874 23259 (residue_even 44203 5 460 38604 8874 (residue_even 44203 5 230 42324 38604 (residue_even 44203 5 115 42874 42324 (residue_odd 44203 5 57 36694 42874 (residue_odd 44203 5 28 31707 36694 (residue_even 44203 5 14 9588 31707 (residue_even 44203 5 7 33922 9588 (residue_odd 44203 5 3 125 33922 (residue_odd 44203 5 1 5 125 (residue_odd 44203 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort53 : (5:ZMod 44203)^834=(10484:ZMod 44203) := (residue_even 44203 5 417 1445 10484 (residue_odd 44203 5 208 44186 1445 (residue_even 44203 5 104 18585 44186 (residue_even 44203 5 52 11356 18585 (residue_even 44203 5 26 11877 11356 (residue_even 44203 5 13 37280 11877 (residue_odd 44203 5 6 15625 37280 (residue_even 44203 5 3 125 15625 (residue_odd 44203 5 1 5 125 (residue_odd 44203 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort139 : (5:ZMod 44203)^318=(38821:ZMod 44203) := (residue_even 44203 5 159 40431 38821 (residue_odd 44203 5 79 15092 40431 (residue_odd 44203 5 39 37312 15092 (residue_odd 44203 5 19 37069 37312 (residue_odd 44203 5 9 8193 37069 (residue_odd 44203 5 4 625 8193 (residue_even 44203 5 2 25 625 (residue_even 44203 5 1 5 25 (residue_odd 44203 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 44203 5 [2, 3, 53, 139] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_139
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (5:ZMod 44203)^22101 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 44203)^14734 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (5:ZMod 44203)^834 ≠ 1
      rw [hshort53]
      decide +kernel
    · change (5:ZMod 44203)^318 ≠ 1
      rw [hshort139]
      decide +kernel
#check prime_44203

theorem prime_45821 : Nat.Prime 45821 := by
  have hmain : (2:ZMod 45821)^45820=1 := (residue_even 45821 2 22910 45820 1 (residue_even 45821 2 11455 36614 45820 (residue_odd 45821 2 5727 41218 36614 (residue_odd 45821 2 2863 15026 41218 (residue_odd 45821 2 1431 17485 15026 (residue_odd 45821 2 715 3476 17485 (residue_odd 45821 2 357 40819 3476 (residue_odd 45821 2 178 27182 40819 (residue_even 45821 2 89 7890 27182 (residue_odd 45821 2 44 24270 7890 (residue_even 45821 2 22 24593 24270 (residue_even 45821 2 11 2048 24593 (residue_odd 45821 2 5 32 2048 (residue_odd 45821 2 2 4 32 (residue_even 45821 2 1 2 4 (residue_odd 45821 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 45821)^22910=(45820:ZMod 45821) := (residue_even 45821 2 11455 36614 45820 (residue_odd 45821 2 5727 41218 36614 (residue_odd 45821 2 2863 15026 41218 (residue_odd 45821 2 1431 17485 15026 (residue_odd 45821 2 715 3476 17485 (residue_odd 45821 2 357 40819 3476 (residue_odd 45821 2 178 27182 40819 (residue_even 45821 2 89 7890 27182 (residue_odd 45821 2 44 24270 7890 (residue_even 45821 2 22 24593 24270 (residue_even 45821 2 11 2048 24593 (residue_odd 45821 2 5 32 2048 (residue_odd 45821 2 2 4 32 (residue_even 45821 2 1 2 4 (residue_odd 45821 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (2:ZMod 45821)^9164=(6178:ZMod 45821) := (residue_even 45821 2 4582 379 6178 (residue_even 45821 2 2291 22375 379 (residue_odd 45821 2 1145 25135 22375 (residue_odd 45821 2 572 39461 25135 (residue_even 45821 2 286 24283 39461 (residue_even 45821 2 143 547 24283 (residue_odd 45821 2 71 19343 547 (residue_odd 45821 2 35 36740 19343 (residue_odd 45821 2 17 39430 36740 (residue_odd 45821 2 8 256 39430 (residue_even 45821 2 4 16 256 (residue_even 45821 2 2 4 16 (residue_even 45821 2 1 2 4 (residue_odd 45821 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort29 : (2:ZMod 45821)^1580=(37962:ZMod 45821) := (residue_even 45821 2 790 40671 37962 (residue_even 45821 2 395 24766 40671 (residue_odd 45821 2 197 40638 24766 (residue_odd 45821 2 98 7432 40638 (residue_even 45821 2 49 43504 7432 (residue_odd 45821 2 24 6730 43504 (residue_even 45821 2 12 4096 6730 (residue_even 45821 2 6 64 4096 (residue_even 45821 2 3 8 64 (residue_odd 45821 2 1 2 8 (residue_odd 45821 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort79 : (2:ZMod 45821)^580=(21396:ZMod 45821) := (residue_even 45821 2 290 21960 21396 (residue_even 45821 2 145 2188 21960 (residue_odd 45821 2 72 38686 2188 (residue_even 45821 2 36 27659 38686 (residue_even 45821 2 18 33039 27659 (residue_even 45821 2 9 512 33039 (residue_odd 45821 2 4 16 512 (residue_even 45821 2 2 4 16 (residue_even 45821 2 1 2 4 (residue_odd 45821 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 45821 2 [2, 2, 5, 29, 79] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_79
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2:ZMod 45821)^22910 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 45821)^22910 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 45821)^9164 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (2:ZMod 45821)^1580 ≠ 1
      rw [hshort29]
      decide +kernel
    · change (2:ZMod 45821)^580 ≠ 1
      rw [hshort79]
      decide +kernel
#check prime_45821

theorem prime_47807 : Nat.Prime 47807 := by
  have hmain : (5:ZMod 47807)^47806=1 := (residue_even 47807 5 23903 47806 1 (residue_odd 47807 5 11951 38529 47806 (residue_odd 47807 5 5975 24986 38529 (residue_odd 47807 5 2987 46300 24986 (residue_odd 47807 5 1493 29655 46300 (residue_odd 47807 5 746 12006 29655 (residue_even 47807 5 373 6877 12006 (residue_odd 47807 5 186 1774 6877 (residue_even 47807 5 93 24329 1774 (residue_odd 47807 5 46 39586 24329 (residue_even 47807 5 23 46593 39586 (residue_odd 47807 5 11 17178 46593 (residue_odd 47807 5 5 3125 17178 (residue_odd 47807 5 2 25 3125 (residue_even 47807 5 1 5 25 (residue_odd 47807 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (5:ZMod 47807)^23903=(47806:ZMod 47807) := (residue_odd 47807 5 11951 38529 47806 (residue_odd 47807 5 5975 24986 38529 (residue_odd 47807 5 2987 46300 24986 (residue_odd 47807 5 1493 29655 46300 (residue_odd 47807 5 746 12006 29655 (residue_even 47807 5 373 6877 12006 (residue_odd 47807 5 186 1774 6877 (residue_even 47807 5 93 24329 1774 (residue_odd 47807 5 46 39586 24329 (residue_even 47807 5 23 46593 39586 (residue_odd 47807 5 11 17178 46593 (residue_odd 47807 5 5 3125 17178 (residue_odd 47807 5 2 25 3125 (residue_even 47807 5 1 5 25 (residue_odd 47807 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort11 : (5:ZMod 47807)^4346=(43218:ZMod 47807) := (residue_even 47807 5 2173 34985 43218 (residue_odd 47807 5 1086 13141 34985 (residue_even 47807 5 543 34110 13141 (residue_odd 47807 5 271 6208 34110 (residue_odd 47807 5 135 2167 6208 (residue_odd 47807 5 67 32054 2167 (residue_odd 47807 5 33 45759 32054 (residue_odd 47807 5 16 41796 45759 (residue_even 47807 5 8 8169 41796 (residue_even 47807 5 4 625 8169 (residue_even 47807 5 2 25 625 (residue_even 47807 5 1 5 25 (residue_odd 47807 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort41 : (5:ZMod 47807)^1166=(33726:ZMod 47807) := (residue_even 47807 5 583 30105 33726 (residue_odd 47807 5 291 12757 30105 (residue_odd 47807 5 145 6176 12757 (residue_odd 47807 5 72 13085 6176 (residue_even 47807 5 36 30842 13085 (residue_even 47807 5 18 40953 30842 (residue_even 47807 5 9 40845 40953 (residue_odd 47807 5 4 625 40845 (residue_even 47807 5 2 25 625 (residue_even 47807 5 1 5 25 (residue_odd 47807 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort53 : (5:ZMod 47807)^902=(17621:ZMod 47807) := (residue_even 47807 5 451 457 17621 (residue_odd 47807 5 225 39694 457 (residue_odd 47807 5 112 47057 39694 (residue_even 47807 5 56 308 47057 (residue_even 47807 5 28 30810 308 (residue_even 47807 5 14 43742 30810 (residue_even 47807 5 7 30318 43742 (residue_odd 47807 5 3 125 30318 (residue_odd 47807 5 1 5 125 (residue_odd 47807 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 47807 5 [2, 11, 41, 53] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_41
    · exact prime_53
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (5:ZMod 47807)^23903 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 47807)^4346 ≠ 1
      rw [hshort11]
      decide +kernel
    · change (5:ZMod 47807)^1166 ≠ 1
      rw [hshort41]
      decide +kernel
    · change (5:ZMod 47807)^902 ≠ 1
      rw [hshort53]
      decide +kernel
#check prime_47807

theorem prime_52501 : Nat.Prime 52501 := by
  have hmain : (10:ZMod 52501)^52500=1 := (residue_even 52501 10 26250 52500 1 (residue_even 52501 10 13125 13843 52500 (residue_odd 52501 10 6562 4638 13843 (residue_even 52501 10 3281 48545 4638 (residue_odd 52501 10 1640 5147 48545 (residue_even 52501 10 820 44922 5147 (residue_even 52501 10 410 51480 44922 (residue_even 52501 10 205 12679 51480 (residue_odd 52501 10 102 13883 12679 (residue_even 52501 10 51 9832 13883 (residue_odd 52501 10 25 29426 9832 (residue_odd 52501 10 12 12744 29426 (residue_even 52501 10 6 2481 12744 (residue_even 52501 10 3 1000 2481 (residue_odd 52501 10 1 10 1000 (residue_odd 52501 10 0 1 10 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (10:ZMod 52501)^26250=(52500:ZMod 52501) := (residue_even 52501 10 13125 13843 52500 (residue_odd 52501 10 6562 4638 13843 (residue_even 52501 10 3281 48545 4638 (residue_odd 52501 10 1640 5147 48545 (residue_even 52501 10 820 44922 5147 (residue_even 52501 10 410 51480 44922 (residue_even 52501 10 205 12679 51480 (residue_odd 52501 10 102 13883 12679 (residue_even 52501 10 51 9832 13883 (residue_odd 52501 10 25 29426 9832 (residue_odd 52501 10 12 12744 29426 (residue_even 52501 10 6 2481 12744 (residue_even 52501 10 3 1000 2481 (residue_odd 52501 10 1 10 1000 (residue_odd 52501 10 0 1 10 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (10:ZMod 52501)^17500=(45215:ZMod 52501) := (residue_even 52501 10 8750 45216 45215 (residue_even 52501 10 4375 5677 45216 (residue_odd 52501 10 2187 31814 5677 (residue_odd 52501 10 1093 30387 31814 (residue_odd 52501 10 546 28282 30387 (residue_even 52501 10 273 50689 28282 (residue_odd 52501 10 136 7994 50689 (residue_even 52501 10 68 12269 7994 (residue_even 52501 10 34 10438 12269 (residue_even 52501 10 17 43227 10438 (residue_odd 52501 10 8 38096 43227 (residue_even 52501 10 4 10000 38096 (residue_even 52501 10 2 100 10000 (residue_even 52501 10 1 10 100 (residue_odd 52501 10 0 1 10 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (10:ZMod 52501)^10500=(36776:ZMod 52501) := (residue_even 52501 10 5250 24599 36776 (residue_even 52501 10 2625 5735 24599 (residue_odd 52501 10 1312 45870 5735 (residue_even 52501 10 656 31683 45870 (residue_even 52501 10 328 3380 31683 (residue_even 52501 10 164 30987 3380 (residue_even 52501 10 82 28285 30987 (residue_even 52501 10 41 31848 28285 (residue_odd 52501 10 20 18677 31848 (residue_even 52501 10 10 29528 18677 (residue_even 52501 10 5 47499 29528 (residue_odd 52501 10 2 100 47499 (residue_even 52501 10 1 10 100 (residue_odd 52501 10 0 1 10 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7 : (10:ZMod 52501)^7500=(16823:ZMod 52501) := (residue_even 52501 10 3750 7945 16823 (residue_even 52501 10 1875 49109 7945 (residue_odd 52501 10 937 31081 49109 (residue_odd 52501 10 468 15985 31081 (residue_even 52501 10 234 33663 15985 (residue_even 52501 10 117 47066 33663 (residue_odd 52501 10 58 12274 47066 (residue_even 52501 10 29 44396 12274 (residue_odd 52501 10 14 14376 44396 (residue_even 52501 10 7 24810 14376 (residue_odd 52501 10 3 1000 24810 (residue_odd 52501 10 1 10 1000 (residue_odd 52501 10 0 1 10 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 52501 10 [2, 2, 3, 5, 5, 5, 5, 7] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (10:ZMod 52501)^26250 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (10:ZMod 52501)^26250 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (10:ZMod 52501)^17500 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (10:ZMod 52501)^10500 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (10:ZMod 52501)^10500 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (10:ZMod 52501)^10500 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (10:ZMod 52501)^10500 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (10:ZMod 52501)^7500 ≠ 1
      rw [hshort7]
      decide +kernel
#check prime_52501

theorem prime_65101 : Nat.Prime 65101 := by
  have hmain : (2:ZMod 65101)^65100=1 := (residue_even 65101 2 32550 65100 1 (residue_even 65101 2 16275 12760 65100 (residue_odd 65101 2 8137 38931 12760 (residue_odd 65101 2 4068 11650 38931 (residue_even 65101 2 2034 31956 11650 (residue_even 65101 2 1017 18345 31956 (residue_odd 65101 2 508 29888 18345 (residue_even 65101 2 254 3797 29888 (residue_even 65101 2 127 49667 3797 (residue_odd 65101 2 63 47459 49667 (residue_odd 65101 2 31 62062 47459 (residue_odd 65101 2 15 32768 62062 (residue_odd 65101 2 7 128 32768 (residue_odd 65101 2 3 8 128 (residue_odd 65101 2 1 2 8 (residue_odd 65101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 65101)^32550=(65100:ZMod 65101) := (residue_even 65101 2 16275 12760 65100 (residue_odd 65101 2 8137 38931 12760 (residue_odd 65101 2 4068 11650 38931 (residue_even 65101 2 2034 31956 11650 (residue_even 65101 2 1017 18345 31956 (residue_odd 65101 2 508 29888 18345 (residue_even 65101 2 254 3797 29888 (residue_even 65101 2 127 49667 3797 (residue_odd 65101 2 63 47459 49667 (residue_odd 65101 2 31 62062 47459 (residue_odd 65101 2 15 32768 62062 (residue_odd 65101 2 7 128 32768 (residue_odd 65101 2 3 8 128 (residue_odd 65101 2 1 2 8 (residue_odd 65101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (2:ZMod 65101)^21700=(24812:ZMod 65101) := (residue_even 65101 2 10850 24813 24812 (residue_even 65101 2 5425 50144 24813 (residue_odd 65101 2 2712 63649 50144 (residue_even 65101 2 1356 14967 63649 (residue_even 65101 2 678 11172 14967 (residue_even 65101 2 339 21836 11172 (residue_odd 65101 2 169 45807 21836 (residue_odd 65101 2 84 49433 45807 (residue_even 65101 2 42 25824 49433 (residue_even 65101 2 21 13920 25824 (residue_odd 65101 2 10 1024 13920 (residue_even 65101 2 5 32 1024 (residue_odd 65101 2 2 4 32 (residue_even 65101 2 1 2 4 (residue_odd 65101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (2:ZMod 65101)^13020=(31940:ZMod 65101) := (residue_even 65101 2 6510 3475 31940 (residue_even 65101 2 3255 12882 3475 (residue_odd 65101 2 1627 37367 12882 (residue_odd 65101 2 813 64263 37367 (residue_odd 65101 2 406 6187 64263 (residue_even 65101 2 203 23023 6187 (residue_odd 65101 2 101 40050 23023 (residue_odd 65101 2 50 35743 40050 (residue_even 65101 2 25 27417 35743 (residue_odd 65101 2 12 4096 27417 (residue_even 65101 2 6 64 4096 (residue_even 65101 2 3 8 64 (residue_odd 65101 2 1 2 8 (residue_odd 65101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7 : (2:ZMod 65101)^9300=(7782:ZMod 65101) := (residue_even 65101 2 4650 44500 7782 (residue_even 65101 2 2325 34317 44500 (residue_odd 65101 2 1162 26794 34317 (residue_even 65101 2 581 56162 26794 (residue_odd 65101 2 290 2216 56162 (residue_even 65101 2 145 31553 2216 (residue_odd 65101 2 72 16335 31553 (residue_even 65101 2 36 32954 16335 (residue_even 65101 2 18 1740 32954 (residue_even 65101 2 9 512 1740 (residue_odd 65101 2 4 16 512 (residue_even 65101 2 2 4 16 (residue_even 65101 2 1 2 4 (residue_odd 65101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort31 : (2:ZMod 65101)^2100=(55264:ZMod 65101) := (residue_even 65101 2 1050 34206 55264 (residue_even 65101 2 525 27261 34206 (residue_odd 65101 2 262 60618 27261 (residue_even 65101 2 131 13460 60618 (residue_odd 65101 2 65 59634 13460 (residue_odd 65101 2 32 59023 59634 (residue_even 65101 2 16 435 59023 (residue_even 65101 2 8 256 435 (residue_even 65101 2 4 16 256 (residue_even 65101 2 2 4 16 (residue_even 65101 2 1 2 4 (residue_odd 65101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 65101 2 [2, 2, 3, 5, 5, 7, 31] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2:ZMod 65101)^32550 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 65101)^32550 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 65101)^21700 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (2:ZMod 65101)^13020 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (2:ZMod 65101)^13020 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (2:ZMod 65101)^9300 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (2:ZMod 65101)^2100 ≠ 1
      rw [hshort31]
      decide +kernel
#check prime_65101

theorem prime_97649 : Nat.Prime 97649 := by
  have hmain : (3:ZMod 97649)^97648=1 := (residue_even 97649 3 48824 97648 1 (residue_even 97649 3 24412 50265 97648 (residue_even 97649 3 12206 55935 50265 (residue_even 97649 3 6103 25743 55935 (residue_odd 97649 3 3051 61180 25743 (residue_odd 97649 3 1525 18470 61180 (residue_odd 97649 3 762 35157 18470 (residue_even 97649 3 381 5899 35157 (residue_odd 97649 3 190 57787 5899 (residue_even 97649 3 95 9548 57787 (residue_odd 97649 3 47 80299 9548 (residue_odd 97649 3 23 70874 80299 (residue_odd 97649 3 11 79498 70874 (residue_odd 97649 3 5 243 79498 (residue_odd 97649 3 2 9 243 (residue_even 97649 3 1 3 9 (residue_odd 97649 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 97649)^48824=(97648:ZMod 97649) := (residue_even 97649 3 24412 50265 97648 (residue_even 97649 3 12206 55935 50265 (residue_even 97649 3 6103 25743 55935 (residue_odd 97649 3 3051 61180 25743 (residue_odd 97649 3 1525 18470 61180 (residue_odd 97649 3 762 35157 18470 (residue_even 97649 3 381 5899 35157 (residue_odd 97649 3 190 57787 5899 (residue_even 97649 3 95 9548 57787 (residue_odd 97649 3 47 80299 9548 (residue_odd 97649 3 23 70874 80299 (residue_odd 97649 3 11 79498 70874 (residue_odd 97649 3 5 243 79498 (residue_odd 97649 3 2 9 243 (residue_even 97649 3 1 3 9 (residue_odd 97649 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort17 : (3:ZMod 97649)^5744=(14238:ZMod 97649) := (residue_even 97649 3 2872 95719 14238 (residue_even 97649 3 1436 12476 95719 (residue_even 97649 3 718 61073 12476 (residue_even 97649 3 359 33107 61073 (residue_odd 97649 3 179 90028 33107 (residue_odd 97649 3 89 79445 90028 (residue_odd 97649 3 44 71690 79445 (residue_even 97649 3 22 88724 71690 (residue_even 97649 3 11 79498 88724 (residue_odd 97649 3 5 243 79498 (residue_odd 97649 3 2 9 243 (residue_even 97649 3 1 3 9 (residue_odd 97649 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort359 : (3:ZMod 97649)^272=(95782:ZMod 97649) := (residue_even 97649 3 136 42534 95782 (residue_even 97649 3 68 57578 42534 (residue_even 97649 3 34 91601 57578 (residue_even 97649 3 17 48185 91601 (residue_odd 97649 3 8 6561 48185 (residue_even 97649 3 4 81 6561 (residue_even 97649 3 2 9 81 (residue_even 97649 3 1 3 9 (residue_odd 97649 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 97649 3 [2, 2, 2, 2, 17, 359] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_359
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3:ZMod 97649)^48824 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 97649)^48824 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 97649)^48824 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 97649)^48824 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 97649)^5744 ≠ 1
      rw [hshort17]
      decide +kernel
    · change (3:ZMod 97649)^272 ≠ 1
      rw [hshort359]
      decide +kernel
#check prime_97649

theorem prime_98773 : Nat.Prime 98773 := by
  have hmain : (2:ZMod 98773)^98772=1 := (residue_even 98773 2 49386 98772 1 (residue_even 98773 2 24693 79476 98772 (residue_odd 98773 2 12346 9648 79476 (residue_even 98773 2 6173 89680 9648 (residue_odd 98773 2 3086 71786 89680 (residue_even 98773 2 1543 57399 71786 (residue_odd 98773 2 771 36239 57399 (residue_odd 98773 2 385 8770 36239 (residue_odd 98773 2 192 54238 8770 (residue_even 98773 2 96 63328 54238 (residue_even 98773 2 48 71489 63328 (residue_even 98773 2 24 84579 71489 (residue_even 98773 2 12 4096 84579 (residue_even 98773 2 6 64 4096 (residue_even 98773 2 3 8 64 (residue_odd 98773 2 1 2 8 (residue_odd 98773 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 98773)^49386=(98772:ZMod 98773) := (residue_even 98773 2 24693 79476 98772 (residue_odd 98773 2 12346 9648 79476 (residue_even 98773 2 6173 89680 9648 (residue_odd 98773 2 3086 71786 89680 (residue_even 98773 2 1543 57399 71786 (residue_odd 98773 2 771 36239 57399 (residue_odd 98773 2 385 8770 36239 (residue_odd 98773 2 192 54238 8770 (residue_even 98773 2 96 63328 54238 (residue_even 98773 2 48 71489 63328 (residue_even 98773 2 24 84579 71489 (residue_even 98773 2 12 4096 84579 (residue_even 98773 2 6 64 4096 (residue_even 98773 2 3 8 64 (residue_odd 98773 2 1 2 8 (residue_odd 98773 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (2:ZMod 98773)^32924=(39675:ZMod 98773) := (residue_even 98773 2 16462 39676 39675 (residue_even 98773 2 8231 18952 39676 (residue_odd 98773 2 4115 10424 18952 (residue_odd 98773 2 2057 61709 10424 (residue_odd 98773 2 1028 83979 61709 (residue_even 98773 2 514 75106 83979 (residue_even 98773 2 257 50276 75106 (residue_odd 98773 2 128 68357 50276 (residue_even 98773 2 64 3395 68357 (residue_even 98773 2 32 20937 3395 (residue_even 98773 2 16 65536 20937 (residue_even 98773 2 8 256 65536 (residue_even 98773 2 4 16 256 (residue_even 98773 2 2 4 16 (residue_even 98773 2 1 2 4 (residue_odd 98773 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort8231 : (2:ZMod 98773)^12=(4096:ZMod 98773) := (residue_even 98773 2 6 64 4096 (residue_even 98773 2 3 8 64 (residue_odd 98773 2 1 2 8 (residue_odd 98773 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 98773 2 [2, 2, 3, 8231] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_8231
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2:ZMod 98773)^49386 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 98773)^49386 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 98773)^32924 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (2:ZMod 98773)^12 ≠ 1
      rw [hshort8231]
      decide +kernel
#check prime_98773

theorem prime_103357 : Nat.Prime 103357 := by
  have hmain : (6:ZMod 103357)^103356=1 := (residue_even 103357 6 51678 103356 1 (residue_even 103357 6 25839 73403 103356 (residue_odd 103357 6 12919 81723 73403 (residue_odd 103357 6 6459 89367 81723 (residue_odd 103357 6 3229 18014 89367 (residue_odd 103357 6 1614 48822 18014 (residue_even 103357 6 807 44182 48822 (residue_odd 103357 6 403 86232 44182 (residue_odd 103357 6 201 68145 86232 (residue_odd 103357 6 100 26434 68145 (residue_even 103357 6 50 52073 26434 (residue_even 103357 6 25 62306 52073 (residue_odd 103357 6 12 83916 62306 (residue_even 103357 6 6 46656 83916 (residue_even 103357 6 3 216 46656 (residue_odd 103357 6 1 6 216 (residue_odd 103357 6 0 1 6 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (6:ZMod 103357)^51678=(103356:ZMod 103357) := (residue_even 103357 6 25839 73403 103356 (residue_odd 103357 6 12919 81723 73403 (residue_odd 103357 6 6459 89367 81723 (residue_odd 103357 6 3229 18014 89367 (residue_odd 103357 6 1614 48822 18014 (residue_even 103357 6 807 44182 48822 (residue_odd 103357 6 403 86232 44182 (residue_odd 103357 6 201 68145 86232 (residue_odd 103357 6 100 26434 68145 (residue_even 103357 6 50 52073 26434 (residue_even 103357 6 25 62306 52073 (residue_odd 103357 6 12 83916 62306 (residue_even 103357 6 6 46656 83916 (residue_even 103357 6 3 216 46656 (residue_odd 103357 6 1 6 216 (residue_odd 103357 6 0 1 6 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (6:ZMod 103357)^34452=(87253:ZMod 103357) := (residue_even 103357 6 17226 87254 87253 (residue_even 103357 6 8613 91260 87254 (residue_odd 103357 6 4306 30128 91260 (residue_even 103357 6 2153 102691 30128 (residue_odd 103357 6 1076 69188 102691 (residue_even 103357 6 538 86749 69188 (residue_even 103357 6 269 45689 86749 (residue_odd 103357 6 134 83748 45689 (residue_even 103357 6 67 85501 83748 (residue_odd 103357 6 33 55069 85501 (residue_odd 103357 6 16 23572 55069 (residue_even 103357 6 8 25904 23572 (residue_even 103357 6 4 1296 25904 (residue_even 103357 6 2 36 1296 (residue_even 103357 6 1 6 36 (residue_odd 103357 6 0 1 6 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort11 : (6:ZMod 103357)^9396=(30031:ZMod 103357) := (residue_even 103357 6 4698 32739 30031 (residue_even 103357 6 2349 19285 32739 (residue_odd 103357 6 1174 66408 19285 (residue_even 103357 6 587 44951 66408 (residue_odd 103357 6 293 75628 44951 (residue_odd 103357 6 146 37953 75628 (residue_even 103357 6 73 71241 37953 (residue_odd 103357 6 36 8849 71241 (residue_even 103357 6 18 21736 8849 (residue_even 103357 6 9 52067 21736 (residue_odd 103357 6 4 1296 52067 (residue_even 103357 6 2 36 1296 (residue_even 103357 6 1 6 36 (residue_odd 103357 6 0 1 6 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort29 : (6:ZMod 103357)^3564=(24908:ZMod 103357) := (residue_even 103357 6 1782 71201 24908 (residue_even 103357 6 891 47354 71201 (residue_odd 103357 6 445 69255 47354 (residue_odd 103357 6 222 26588 69255 (residue_even 103357 6 111 101292 26588 (residue_odd 103357 6 55 70279 101292 (residue_odd 103357 6 27 72519 70279 (residue_odd 103357 6 13 90068 72519 (residue_odd 103357 6 6 46656 90068 (residue_even 103357 6 3 216 46656 (residue_odd 103357 6 1 6 216 (residue_odd 103357 6 0 1 6 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 103357 6 [2, 2, 3, 3, 3, 3, 11, 29] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_29
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (6:ZMod 103357)^51678 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (6:ZMod 103357)^51678 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (6:ZMod 103357)^34452 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (6:ZMod 103357)^34452 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (6:ZMod 103357)^34452 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (6:ZMod 103357)^34452 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (6:ZMod 103357)^9396 ≠ 1
      rw [hshort11]
      decide +kernel
    · change (6:ZMod 103357)^3564 ≠ 1
      rw [hshort29]
      decide +kernel
#check prime_103357

theorem prime_115057 : Nat.Prime 115057 := by
  have hmain : (5:ZMod 115057)^115056=1 := (residue_even 115057 5 57528 115056 1 (residue_even 115057 5 28764 77270 115056 (residue_even 115057 5 14382 85262 77270 (residue_even 115057 5 7191 102173 85262 (residue_odd 115057 5 3595 66672 102173 (residue_odd 115057 5 1797 1824 66672 (residue_odd 115057 5 898 107163 1824 (residue_even 115057 5 449 14824 107163 (residue_odd 115057 5 224 101444 14824 (residue_even 115057 5 112 79681 101444 (residue_even 115057 5 56 23463 79681 (residue_even 115057 5 28 16845 23463 (residue_even 115057 5 14 86946 16845 (residue_even 115057 5 7 78125 86946 (residue_odd 115057 5 3 125 78125 (residue_odd 115057 5 1 5 125 (residue_odd 115057 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (5:ZMod 115057)^57528=(115056:ZMod 115057) := (residue_even 115057 5 28764 77270 115056 (residue_even 115057 5 14382 85262 77270 (residue_even 115057 5 7191 102173 85262 (residue_odd 115057 5 3595 66672 102173 (residue_odd 115057 5 1797 1824 66672 (residue_odd 115057 5 898 107163 1824 (residue_even 115057 5 449 14824 107163 (residue_odd 115057 5 224 101444 14824 (residue_even 115057 5 112 79681 101444 (residue_even 115057 5 56 23463 79681 (residue_even 115057 5 28 16845 23463 (residue_even 115057 5 14 86946 16845 (residue_even 115057 5 7 78125 86946 (residue_odd 115057 5 3 125 78125 (residue_odd 115057 5 1 5 125 (residue_odd 115057 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (5:ZMod 115057)^38352=(28458:ZMod 115057) := (residue_even 115057 5 19176 28459 28458 (residue_even 115057 5 9588 19724 28459 (residue_even 115057 5 4794 3656 19724 (residue_even 115057 5 2397 49972 3656 (residue_odd 115057 5 1198 108676 49972 (residue_even 115057 5 599 42950 108676 (residue_odd 115057 5 299 19668 42950 (residue_odd 115057 5 149 102220 19668 (residue_odd 115057 5 74 970 102220 (residue_even 115057 5 37 71589 970 (residue_odd 115057 5 18 34346 71589 (residue_even 115057 5 9 112213 34346 (residue_odd 115057 5 4 625 112213 (residue_even 115057 5 2 25 625 (residue_even 115057 5 1 5 25 (residue_odd 115057 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort17 : (5:ZMod 115057)^6768=(109237:ZMod 115057) := (residue_even 115057 5 3384 17586 109237 (residue_even 115057 5 1692 108531 17586 (residue_even 115057 5 846 4973 108531 (residue_even 115057 5 423 25465 4973 (residue_odd 115057 5 211 73254 25465 (residue_odd 115057 5 105 79443 73254 (residue_odd 115057 5 52 2983 79443 (residue_even 115057 5 26 69708 2983 (residue_even 115057 5 13 63412 69708 (residue_odd 115057 5 6 15625 63412 (residue_even 115057 5 3 125 15625 (residue_odd 115057 5 1 5 125 (residue_odd 115057 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort47 : (5:ZMod 115057)^2448=(59555:ZMod 115057) := (residue_even 115057 5 1224 3614 59555 (residue_even 115057 5 612 31153 3614 (residue_even 115057 5 306 91322 31153 (residue_even 115057 5 153 30865 91322 (residue_odd 115057 5 76 24250 30865 (residue_even 115057 5 38 12774 24250 (residue_even 115057 5 19 56673 12774 (residue_odd 115057 5 9 112213 56673 (residue_odd 115057 5 4 625 112213 (residue_even 115057 5 2 25 625 (residue_even 115057 5 1 5 25 (residue_odd 115057 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 115057 5 [2, 2, 2, 2, 3, 3, 17, 47] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_47
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5:ZMod 115057)^57528 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 115057)^57528 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 115057)^57528 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 115057)^57528 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 115057)^38352 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (5:ZMod 115057)^38352 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (5:ZMod 115057)^6768 ≠ 1
      rw [hshort17]
      decide +kernel
    · change (5:ZMod 115057)^2448 ≠ 1
      rw [hshort47]
      decide +kernel
#check prime_115057

theorem prime_128351 : Nat.Prime 128351 := by
  have hmain : (11:ZMod 128351)^128350=1 := (residue_even 128351 11 64175 128350 1 (residue_odd 128351 11 32087 70831 128350 (residue_odd 128351 11 16043 59108 70831 (residue_odd 128351 11 8021 23202 59108 (residue_odd 128351 11 4010 90640 23202 (residue_even 128351 11 2005 120570 90640 (residue_odd 128351 11 1002 54628 120570 (residue_even 128351 11 501 3518 54628 (residue_odd 128351 11 250 1986 3518 (residue_even 128351 11 125 85742 1986 (residue_odd 128351 11 62 93384 85742 (residue_even 128351 11 31 116320 93384 (residue_odd 128351 11 15 44456 116320 (residue_odd 128351 11 7 106170 44456 (residue_odd 128351 11 3 1331 106170 (residue_odd 128351 11 1 11 1331 (residue_odd 128351 11 0 1 11 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (11:ZMod 128351)^64175=(128350:ZMod 128351) := (residue_odd 128351 11 32087 70831 128350 (residue_odd 128351 11 16043 59108 70831 (residue_odd 128351 11 8021 23202 59108 (residue_odd 128351 11 4010 90640 23202 (residue_even 128351 11 2005 120570 90640 (residue_odd 128351 11 1002 54628 120570 (residue_even 128351 11 501 3518 54628 (residue_odd 128351 11 250 1986 3518 (residue_even 128351 11 125 85742 1986 (residue_odd 128351 11 62 93384 85742 (residue_even 128351 11 31 116320 93384 (residue_odd 128351 11 15 44456 116320 (residue_odd 128351 11 7 106170 44456 (residue_odd 128351 11 3 1331 106170 (residue_odd 128351 11 1 11 1331 (residue_odd 128351 11 0 1 11 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (11:ZMod 128351)^25670=(91962:ZMod 128351) := (residue_even 128351 11 12835 111415 91962 (residue_odd 128351 11 6417 39813 111415 (residue_odd 128351 11 3208 106794 39813 (residue_even 128351 11 1604 108670 106794 (residue_even 128351 11 802 32737 108670 (residue_even 128351 11 401 11824 32737 (residue_odd 128351 11 200 112521 11824 (residue_even 128351 11 100 46178 112521 (residue_even 128351 11 50 3535 46178 (residue_even 128351 11 25 74820 3535 (residue_odd 128351 11 12 121152 74820 (residue_even 128351 11 6 102998 121152 (residue_even 128351 11 3 1331 102998 (residue_odd 128351 11 1 11 1331 (residue_odd 128351 11 0 1 11 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort17 : (11:ZMod 128351)^7550=(94020:ZMod 128351) := (residue_even 128351 11 3775 113507 94020 (residue_odd 128351 11 1887 53159 113507 (residue_odd 128351 11 943 8459 53159 (residue_odd 128351 11 471 64487 8459 (residue_odd 128351 11 235 114614 64487 (residue_odd 128351 11 117 102114 114614 (residue_odd 128351 11 58 10535 102114 (residue_even 128351 11 29 92186 10535 (residue_odd 128351 11 14 27378 92186 (residue_even 128351 11 7 106170 27378 (residue_odd 128351 11 3 1331 106170 (residue_odd 128351 11 1 11 1331 (residue_odd 128351 11 0 1 11 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort151 : (11:ZMod 128351)^850=(110988:ZMod 128351) := (residue_even 128351 11 425 111977 110988 (residue_odd 128351 11 212 112833 111977 (residue_even 128351 11 106 66988 112833 (residue_even 128351 11 53 84449 66988 (residue_odd 128351 11 26 52914 84449 (residue_even 128351 11 13 49162 52914 (residue_odd 128351 11 6 102998 49162 (residue_even 128351 11 3 1331 102998 (residue_odd 128351 11 1 11 1331 (residue_odd 128351 11 0 1 11 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 128351 11 [2, 5, 5, 17, 151] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_151
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (11:ZMod 128351)^64175 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (11:ZMod 128351)^25670 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (11:ZMod 128351)^25670 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (11:ZMod 128351)^7550 ≠ 1
      rw [hshort17]
      decide +kernel
    · change (11:ZMod 128351)^850 ≠ 1
      rw [hshort151]
      decide +kernel
#check prime_128351

theorem prime_135241 : Nat.Prime 135241 := by
  have hmain : (17:ZMod 135241)^135240=1 := (residue_even 135241 17 67620 135240 1 (residue_even 135241 17 33810 74668 135240 (residue_even 135241 17 16905 115933 74668 (residue_odd 135241 17 8452 120645 115933 (residue_even 135241 17 4226 44867 120645 (residue_even 135241 17 2113 57131 44867 (residue_odd 135241 17 1056 39821 57131 (residue_even 135241 17 528 39470 39821 (residue_even 135241 17 264 15337 39470 (residue_even 135241 17 132 93897 15337 (residue_even 135241 17 66 106320 93897 (residue_even 135241 17 33 64310 106320 (residue_odd 135241 17 16 117466 64310 (residue_even 135241 17 8 26661 117466 (residue_even 135241 17 4 83521 26661 (residue_even 135241 17 2 289 83521 (residue_even 135241 17 1 17 289 (residue_odd 135241 17 0 1 17 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (17:ZMod 135241)^67620=(135240:ZMod 135241) := (residue_even 135241 17 33810 74668 135240 (residue_even 135241 17 16905 115933 74668 (residue_odd 135241 17 8452 120645 115933 (residue_even 135241 17 4226 44867 120645 (residue_even 135241 17 2113 57131 44867 (residue_odd 135241 17 1056 39821 57131 (residue_even 135241 17 528 39470 39821 (residue_even 135241 17 264 15337 39470 (residue_even 135241 17 132 93897 15337 (residue_even 135241 17 66 106320 93897 (residue_even 135241 17 33 64310 106320 (residue_odd 135241 17 16 117466 64310 (residue_even 135241 17 8 26661 117466 (residue_even 135241 17 4 83521 26661 (residue_even 135241 17 2 289 83521 (residue_even 135241 17 1 17 289 (residue_odd 135241 17 0 1 17 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (17:ZMod 135241)^45080=(131366:ZMod 135241) := (residue_even 135241 17 22540 131367 131366 (residue_even 135241 17 11270 58001 131367 (residue_even 135241 17 5635 68097 58001 (residue_odd 135241 17 2817 37150 68097 (residue_odd 135241 17 1408 85638 37150 (residue_even 135241 17 704 14630 85638 (residue_even 135241 17 352 38264 14630 (residue_even 135241 17 176 98887 38264 (residue_even 135241 17 88 83438 98887 (residue_even 135241 17 44 3815 83438 (residue_even 135241 17 22 21475 3815 (residue_even 135241 17 11 72205 21475 (residue_odd 135241 17 5 67447 72205 (residue_odd 135241 17 2 289 67447 (residue_even 135241 17 1 17 289 (residue_odd 135241 17 0 1 17 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (17:ZMod 135241)^27048=(22100:ZMod 135241) := (residue_even 135241 17 13524 48327 22100 (residue_even 135241 17 6762 19904 48327 (residue_even 135241 17 3381 50036 19904 (residue_odd 135241 17 1690 39816 50036 (residue_even 135241 17 845 121514 39816 (residue_odd 135241 17 422 112212 121514 (residue_even 135241 17 211 116115 112212 (residue_odd 135241 17 105 101980 116115 (residue_odd 135241 17 52 10483 101980 (residue_even 135241 17 26 47333 10483 (residue_even 135241 17 13 40131 47333 (residue_odd 135241 17 6 64671 40131 (residue_even 135241 17 3 4913 64671 (residue_odd 135241 17 1 17 4913 (residue_odd 135241 17 0 1 17 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7 : (17:ZMod 135241)^19320=(90091:ZMod 135241) := (residue_even 135241 17 9660 22761 90091 (residue_even 135241 17 4830 63917 22761 (residue_even 135241 17 2415 91746 63917 (residue_odd 135241 17 1207 129669 91746 (residue_odd 135241 17 603 15284 129669 (residue_odd 135241 17 301 54530 15284 (residue_odd 135241 17 150 87036 54530 (residue_even 135241 17 75 31407 87036 (residue_odd 135241 17 37 3954 31407 (residue_odd 135241 17 18 2183 3954 (residue_even 135241 17 9 47514 2183 (residue_odd 135241 17 4 83521 47514 (residue_even 135241 17 2 289 83521 (residue_even 135241 17 1 17 289 (residue_odd 135241 17 0 1 17 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort23 : (17:ZMod 135241)^5880=(18890:ZMod 135241) := (residue_even 135241 17 2940 9800 18890 (residue_even 135241 17 1470 96320 9800 (residue_even 135241 17 735 79497 96320 (residue_odd 135241 17 367 118412 79497 (residue_odd 135241 17 183 65893 118412 (residue_odd 135241 17 91 15423 65893 (residue_odd 135241 17 45 64855 15423 (residue_odd 135241 17 22 21475 64855 (residue_even 135241 17 11 72205 21475 (residue_odd 135241 17 5 67447 72205 (residue_odd 135241 17 2 289 67447 (residue_even 135241 17 1 17 289 (residue_odd 135241 17 0 1 17 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 135241 17 [2, 2, 2, 3, 5, 7, 7, 23] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_23
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (17:ZMod 135241)^67620 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (17:ZMod 135241)^67620 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (17:ZMod 135241)^67620 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (17:ZMod 135241)^45080 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (17:ZMod 135241)^27048 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (17:ZMod 135241)^19320 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (17:ZMod 135241)^19320 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (17:ZMod 135241)^5880 ≠ 1
      rw [hshort23]
      decide +kernel
#check prime_135241

theorem prime_200177 : Nat.Prime 200177 := by
  have hmain : (3:ZMod 200177)^200176=1 := (residue_even 200177 3 100088 200176 1 (residue_even 200177 3 50044 37673 200176 (residue_even 200177 3 25022 121913 37673 (residue_even 200177 3 12511 174364 121913 (residue_odd 200177 3 6255 194489 174364 (residue_odd 200177 3 3127 165869 194489 (residue_odd 200177 3 1563 46507 165869 (residue_odd 200177 3 781 28959 46507 (residue_odd 200177 3 390 6682 28959 (residue_even 200177 3 195 69611 6682 (residue_odd 200177 3 97 32691 69611 (residue_odd 200177 3 48 92374 32691 (residue_even 200177 3 24 7358 92374 (residue_even 200177 3 12 131087 7358 (residue_even 200177 3 6 729 131087 (residue_even 200177 3 3 27 729 (residue_odd 200177 3 1 3 27 (residue_odd 200177 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 200177)^100088=(200176:ZMod 200177) := (residue_even 200177 3 50044 37673 200176 (residue_even 200177 3 25022 121913 37673 (residue_even 200177 3 12511 174364 121913 (residue_odd 200177 3 6255 194489 174364 (residue_odd 200177 3 3127 165869 194489 (residue_odd 200177 3 1563 46507 165869 (residue_odd 200177 3 781 28959 46507 (residue_odd 200177 3 390 6682 28959 (residue_even 200177 3 195 69611 6682 (residue_odd 200177 3 97 32691 69611 (residue_odd 200177 3 48 92374 32691 (residue_even 200177 3 24 7358 92374 (residue_even 200177 3 12 131087 7358 (residue_even 200177 3 6 729 131087 (residue_even 200177 3 3 27 729 (residue_odd 200177 3 1 3 27 (residue_odd 200177 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort12511 : (3:ZMod 200177)^16=(8666:ZMod 200177) := (residue_even 200177 3 8 6561 8666 (residue_even 200177 3 4 81 6561 (residue_even 200177 3 2 9 81 (residue_even 200177 3 1 3 9 (residue_odd 200177 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 200177 3 [2, 2, 2, 2, 12511] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_12511
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (3:ZMod 200177)^100088 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 200177)^100088 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 200177)^100088 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 200177)^100088 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 200177)^16 ≠ 1
      rw [hshort12511]
      decide +kernel
#check prime_200177

theorem prime_208433 : Nat.Prime 208433 := by
  have hmain : (3:ZMod 208433)^208432=1 := (residue_even 208433 3 104216 208432 1 (residue_even 208433 3 52108 57521 208432 (residue_even 208433 3 26054 178704 57521 (residue_even 208433 3 13027 144333 178704 (residue_odd 208433 3 6513 36209 144333 (residue_odd 208433 3 3256 116139 36209 (residue_even 208433 3 1628 64270 116139 (residue_even 208433 3 814 16857 64270 (residue_even 208433 3 407 59300 16857 (residue_odd 208433 3 203 38574 59300 (residue_odd 208433 3 101 106373 38574 (residue_odd 208433 3 50 29773 106373 (residue_even 208433 3 25 127123 29773 (residue_odd 208433 3 12 114575 127123 (residue_even 208433 3 6 729 114575 (residue_even 208433 3 3 27 729 (residue_odd 208433 3 1 3 27 (residue_odd 208433 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 208433)^104216=(208432:ZMod 208433) := (residue_even 208433 3 52108 57521 208432 (residue_even 208433 3 26054 178704 57521 (residue_even 208433 3 13027 144333 178704 (residue_odd 208433 3 6513 36209 144333 (residue_odd 208433 3 3256 116139 36209 (residue_even 208433 3 1628 64270 116139 (residue_even 208433 3 814 16857 64270 (residue_even 208433 3 407 59300 16857 (residue_odd 208433 3 203 38574 59300 (residue_odd 208433 3 101 106373 38574 (residue_odd 208433 3 50 29773 106373 (residue_even 208433 3 25 127123 29773 (residue_odd 208433 3 12 114575 127123 (residue_even 208433 3 6 729 114575 (residue_even 208433 3 3 27 729 (residue_odd 208433 3 1 3 27 (residue_odd 208433 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7 : (3:ZMod 208433)^29776=(197404:ZMod 208433) := (residue_even 208433 3 14888 122869 197404 (residue_even 208433 3 7444 181298 122869 (residue_even 208433 3 3722 139353 181298 (residue_even 208433 3 1861 180769 139353 (residue_odd 208433 3 930 147818 180769 (residue_even 208433 3 465 63692 147818 (residue_odd 208433 3 232 123570 63692 (residue_even 208433 3 116 184281 123570 (residue_even 208433 3 58 38932 184281 (residue_even 208433 3 29 83746 38932 (residue_odd 208433 3 14 197443 83746 (residue_even 208433 3 7 2187 197443 (residue_odd 208433 3 3 27 2187 (residue_odd 208433 3 1 3 27 (residue_odd 208433 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort1861 : (3:ZMod 208433)^112=(64033:ZMod 208433) := (residue_even 208433 3 56 27485 64033 (residue_even 208433 3 28 97393 27485 (residue_even 208433 3 14 197443 97393 (residue_even 208433 3 7 2187 197443 (residue_odd 208433 3 3 27 2187 (residue_odd 208433 3 1 3 27 (residue_odd 208433 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 208433 3 [2, 2, 2, 2, 7, 1861] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1861
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3:ZMod 208433)^104216 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 208433)^104216 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 208433)^104216 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 208433)^104216 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 208433)^29776 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (3:ZMod 208433)^112 ≠ 1
      rw [hshort1861]
      decide +kernel
#check prime_208433

theorem prime_209569 : Nat.Prime 209569 := by
  have hmain : (7:ZMod 209569)^209568=1 := (residue_even 209569 7 104784 209568 1 (residue_even 209569 7 52392 145759 209568 (residue_even 209569 7 26196 132668 145759 (residue_even 209569 7 13098 97250 132668 (residue_even 209569 7 6549 19284 97250 (residue_odd 209569 7 3274 64640 19284 (residue_even 209569 7 1637 114415 64640 (residue_odd 209569 7 818 137049 114415 (residue_even 209569 7 409 70890 137049 (residue_odd 209569 7 204 117705 70890 (residue_even 209569 7 102 101686 117705 (residue_even 209569 7 51 133798 101686 (residue_odd 209569 7 25 143963 133798 (residue_odd 209569 7 12 93027 143963 (residue_even 209569 7 6 117649 93027 (residue_even 209569 7 3 343 117649 (residue_odd 209569 7 1 7 343 (residue_odd 209569 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (7:ZMod 209569)^104784=(209568:ZMod 209569) := (residue_even 209569 7 52392 145759 209568 (residue_even 209569 7 26196 132668 145759 (residue_even 209569 7 13098 97250 132668 (residue_even 209569 7 6549 19284 97250 (residue_odd 209569 7 3274 64640 19284 (residue_even 209569 7 1637 114415 64640 (residue_odd 209569 7 818 137049 114415 (residue_even 209569 7 409 70890 137049 (residue_odd 209569 7 204 117705 70890 (residue_even 209569 7 102 101686 117705 (residue_even 209569 7 51 133798 101686 (residue_odd 209569 7 25 143963 133798 (residue_odd 209569 7 12 93027 143963 (residue_even 209569 7 6 117649 93027 (residue_even 209569 7 3 343 117649 (residue_odd 209569 7 1 7 343 (residue_odd 209569 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (7:ZMod 209569)^69856=(23641:ZMod 209569) := (residue_even 209569 7 34928 23642 23641 (residue_even 209569 7 17464 54548 23642 (residue_even 209569 7 8732 152250 54548 (residue_even 209569 7 4366 101516 152250 (residue_even 209569 7 2183 112617 101516 (residue_odd 209569 7 1091 33253 112617 (residue_odd 209569 7 545 135644 33253 (residue_odd 209569 7 272 43544 135644 (residue_even 209569 7 136 95353 43544 (residue_even 209569 7 68 109666 95353 (residue_even 209569 7 34 121409 109666 (residue_even 209569 7 17 120049 121409 (residue_odd 209569 7 8 106438 120049 (residue_even 209569 7 4 2401 106438 (residue_even 209569 7 2 49 2401 (residue_even 209569 7 1 7 49 (residue_odd 209569 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort37 : (7:ZMod 209569)^5664=(20165:ZMod 209569) := (residue_even 209569 7 2832 193325 20165 (residue_even 209569 7 1416 5879 193325 (residue_even 209569 7 708 119328 5879 (residue_even 209569 7 354 45116 119328 (residue_even 209569 7 177 82225 45116 (residue_odd 209569 7 88 144478 82225 (residue_even 209569 7 44 94356 144478 (residue_even 209569 7 22 142780 94356 (residue_even 209569 7 11 43228 142780 (residue_odd 209569 7 5 16807 43228 (residue_odd 209569 7 2 49 16807 (residue_even 209569 7 1 7 49 (residue_odd 209569 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort59 : (7:ZMod 209569)^3552=(81033:ZMod 209569) := (residue_even 209569 7 1776 78664 81033 (residue_even 209569 7 888 132648 78664 (residue_even 209569 7 444 101519 132648 (residue_even 209569 7 222 196195 101519 (residue_even 209569 7 111 25103 196195 (residue_odd 209569 7 55 189290 25103 (residue_odd 209569 7 27 138410 189290 (residue_odd 209569 7 13 22482 138410 (residue_odd 209569 7 6 117649 22482 (residue_even 209569 7 3 343 117649 (residue_odd 209569 7 1 7 343 (residue_odd 209569 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 209569 7 [2, 2, 2, 2, 2, 3, 37, 59] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_59
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7:ZMod 209569)^104784 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (7:ZMod 209569)^104784 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (7:ZMod 209569)^104784 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (7:ZMod 209569)^104784 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (7:ZMod 209569)^104784 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (7:ZMod 209569)^69856 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (7:ZMod 209569)^5664 ≠ 1
      rw [hshort37]
      decide +kernel
    · change (7:ZMod 209569)^3552 ≠ 1
      rw [hshort59]
      decide +kernel
#check prime_209569

theorem prime_232871 : Nat.Prime 232871 := by
  have hmain : (7:ZMod 232871)^232870=1 := (residue_even 232871 7 116435 232870 1 (residue_odd 232871 7 58217 1711 232870 (residue_odd 232871 7 29108 102625 1711 (residue_even 232871 7 14554 56486 102625 (residue_even 232871 7 7277 168248 56486 (residue_odd 232871 7 3638 207453 168248 (residue_even 232871 7 1819 38284 207453 (residue_odd 232871 7 909 24485 38284 (residue_odd 232871 7 454 43223 24485 (residue_even 232871 7 227 8782 43223 (residue_odd 232871 7 113 147700 8782 (residue_odd 232871 7 56 23299 147700 (residue_even 232871 7 28 216527 23299 (residue_even 232871 7 14 24738 216527 (residue_even 232871 7 7 124930 24738 (residue_odd 232871 7 3 343 124930 (residue_odd 232871 7 1 7 343 (residue_odd 232871 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (7:ZMod 232871)^116435=(232870:ZMod 232871) := (residue_odd 232871 7 58217 1711 232870 (residue_odd 232871 7 29108 102625 1711 (residue_even 232871 7 14554 56486 102625 (residue_even 232871 7 7277 168248 56486 (residue_odd 232871 7 3638 207453 168248 (residue_even 232871 7 1819 38284 207453 (residue_odd 232871 7 909 24485 38284 (residue_odd 232871 7 454 43223 24485 (residue_even 232871 7 227 8782 43223 (residue_odd 232871 7 113 147700 8782 (residue_odd 232871 7 56 23299 147700 (residue_even 232871 7 28 216527 23299 (residue_even 232871 7 14 24738 216527 (residue_even 232871 7 7 124930 24738 (residue_odd 232871 7 3 343 124930 (residue_odd 232871 7 1 7 343 (residue_odd 232871 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (7:ZMod 232871)^46574=(215636:ZMod 232871) := (residue_even 232871 7 23287 63501 215636 (residue_odd 232871 7 11643 115672 63501 (residue_odd 232871 7 5821 100802 115672 (residue_odd 232871 7 2910 14085 100802 (residue_even 232871 7 1455 127985 14085 (residue_odd 232871 7 727 137351 127985 (residue_odd 232871 7 363 6804 137351 (residue_odd 232871 7 181 113550 6804 (residue_odd 232871 7 90 20062 113550 (residue_even 232871 7 45 170792 20062 (residue_odd 232871 7 22 145351 170792 (residue_even 232871 7 11 19082 145351 (residue_odd 232871 7 5 16807 19082 (residue_odd 232871 7 2 49 16807 (residue_even 232871 7 1 7 49 (residue_odd 232871 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort11 : (7:ZMod 232871)^21170=(173132:ZMod 232871) := (residue_even 232871 7 10585 135535 173132 (residue_odd 232871 7 5292 152244 135535 (residue_even 232871 7 2646 146942 152244 (residue_even 232871 7 1323 210290 146942 (residue_odd 232871 7 661 140018 210290 (residue_odd 232871 7 330 157529 140018 (residue_even 232871 7 165 162316 157529 (residue_odd 232871 7 82 188981 162316 (residue_even 232871 7 41 225183 188981 (residue_odd 232871 7 20 212075 225183 (residue_even 232871 7 10 2726 212075 (residue_even 232871 7 5 16807 2726 (residue_odd 232871 7 2 49 16807 (residue_even 232871 7 1 7 49 (residue_odd 232871 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort29 : (7:ZMod 232871)^8030=(29916:ZMod 232871) := (residue_even 232871 7 4015 189378 29916 (residue_odd 232871 7 2007 132541 189378 (residue_odd 232871 7 1003 51371 132541 (residue_odd 232871 7 501 176367 51371 (residue_odd 232871 7 250 47104 176367 (residue_even 232871 7 125 48680 47104 (residue_odd 232871 7 62 212381 48680 (residue_even 232871 7 31 215783 212381 (residue_odd 232871 7 15 173166 215783 (residue_odd 232871 7 7 124930 173166 (residue_odd 232871 7 3 343 124930 (residue_odd 232871 7 1 7 343 (residue_odd 232871 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort73 : (7:ZMod 232871)^3190=(223327:ZMod 232871) := (residue_even 232871 7 1595 125382 223327 (residue_odd 232871 7 797 18377 125382 (residue_odd 232871 7 398 201279 18377 (residue_even 232871 7 199 22255 201279 (residue_odd 232871 7 99 127973 22255 (residue_odd 232871 7 49 218632 127973 (residue_odd 232871 7 24 136069 218632 (residue_even 232871 7 12 133574 136069 (residue_even 232871 7 6 117649 133574 (residue_even 232871 7 3 343 117649 (residue_odd 232871 7 1 7 343 (residue_odd 232871 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 232871 7 [2, 5, 11, 29, 73] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_29
    · exact prime_73
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (7:ZMod 232871)^116435 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (7:ZMod 232871)^46574 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (7:ZMod 232871)^21170 ≠ 1
      rw [hshort11]
      decide +kernel
    · change (7:ZMod 232871)^8030 ≠ 1
      rw [hshort29]
      decide +kernel
    · change (7:ZMod 232871)^3190 ≠ 1
      rw [hshort73]
      decide +kernel
#check prime_232871

end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality
