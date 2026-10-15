import RequestProject.Parshin.AbsoluteBudgetCorestriction.Primes.Part06
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality

theorem prime_300239 : Nat.Prime 300239 := by
  have hmain : (7:ZMod 300239)^300238=1 := (residue_even 300239 7 150119 300238 1 (residue_odd 300239 7 75059 113710 300238 (residue_odd 300239 7 37529 85633 113710 (residue_odd 300239 7 18764 234793 85633 (residue_even 300239 7 9382 261611 234793 (residue_even 300239 7 4691 54110 261611 (residue_odd 300239 7 2345 262654 54110 (residue_odd 300239 7 1172 117722 262654 (residue_even 300239 7 586 176524 117722 (residue_even 300239 7 293 235416 176524 (residue_odd 300239 7 146 228236 235416 (residue_even 300239 7 73 106578 228236 (residue_odd 300239 7 36 47159 106578 (residue_even 300239 7 18 272874 47159 (residue_even 300239 7 9 121581 272874 (residue_odd 300239 7 4 2401 121581 (residue_even 300239 7 2 49 2401 (residue_even 300239 7 1 7 49 (residue_odd 300239 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (7:ZMod 300239)^150119=(300238:ZMod 300239) := (residue_odd 300239 7 75059 113710 300238 (residue_odd 300239 7 37529 85633 113710 (residue_odd 300239 7 18764 234793 85633 (residue_even 300239 7 9382 261611 234793 (residue_even 300239 7 4691 54110 261611 (residue_odd 300239 7 2345 262654 54110 (residue_odd 300239 7 1172 117722 262654 (residue_even 300239 7 586 176524 117722 (residue_even 300239 7 293 235416 176524 (residue_odd 300239 7 146 228236 235416 (residue_even 300239 7 73 106578 228236 (residue_odd 300239 7 36 47159 106578 (residue_even 300239 7 18 272874 47159 (residue_even 300239 7 9 121581 272874 (residue_odd 300239 7 4 2401 121581 (residue_even 300239 7 2 49 2401 (residue_even 300239 7 1 7 49 (residue_odd 300239 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort19 : (7:ZMod 300239)^15802=(111486:ZMod 300239) := (residue_even 300239 7 7901 247051 111486 (residue_odd 300239 7 3950 122068 247051 (residue_even 300239 7 1975 97454 122068 (residue_odd 300239 7 987 273949 97454 (residue_odd 300239 7 493 35834 273949 (residue_odd 300239 7 246 141332 35834 (residue_even 300239 7 123 148204 141332 (residue_odd 300239 7 61 72800 148204 (residue_odd 300239 7 30 244629 72800 (residue_even 300239 7 15 196870 244629 (residue_odd 300239 7 7 223065 196870 (residue_odd 300239 7 3 343 223065 (residue_odd 300239 7 1 7 343 (residue_odd 300239 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7901 : (7:ZMod 300239)^38=(209118:ZMod 300239) := (residue_even 300239 7 19 108684 209118 (residue_odd 300239 7 9 121581 108684 (residue_odd 300239 7 4 2401 121581 (residue_even 300239 7 2 49 2401 (residue_even 300239 7 1 7 49 (residue_odd 300239 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 300239 7 [2, 19, 7901] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_7901
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (7:ZMod 300239)^150119 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (7:ZMod 300239)^15802 ≠ 1
      rw [hshort19]
      decide +kernel
    · change (7:ZMod 300239)^38 ≠ 1
      rw [hshort7901]
      decide +kernel
#check prime_300239

theorem prime_304477 : Nat.Prime 304477 := by
  have hmain : (6:ZMod 304477)^304476=1 := (residue_even 304477 6 152238 304476 1 (residue_even 304477 6 76119 262854 304476 (residue_odd 304477 6 38059 129378 262854 (residue_odd 304477 6 19029 229115 129378 (residue_odd 304477 6 9514 153277 229115 (residue_even 304477 6 4757 140165 153277 (residue_odd 304477 6 2378 155662 140165 (residue_even 304477 6 1189 239791 155662 (residue_odd 304477 6 594 144790 239791 (residue_even 304477 6 297 145178 144790 (residue_odd 304477 6 148 236269 145178 (residue_even 304477 6 74 182386 236269 (residue_even 304477 6 37 153573 182386 (residue_odd 304477 6 18 8306 153573 (residue_even 304477 6 9 29955 8306 (residue_odd 304477 6 4 1296 29955 (residue_even 304477 6 2 36 1296 (residue_even 304477 6 1 6 36 (residue_odd 304477 6 0 1 6 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (6:ZMod 304477)^152238=(304476:ZMod 304477) := (residue_even 304477 6 76119 262854 304476 (residue_odd 304477 6 38059 129378 262854 (residue_odd 304477 6 19029 229115 129378 (residue_odd 304477 6 9514 153277 229115 (residue_even 304477 6 4757 140165 153277 (residue_odd 304477 6 2378 155662 140165 (residue_even 304477 6 1189 239791 155662 (residue_odd 304477 6 594 144790 239791 (residue_even 304477 6 297 145178 144790 (residue_odd 304477 6 148 236269 145178 (residue_even 304477 6 74 182386 236269 (residue_even 304477 6 37 153573 182386 (residue_odd 304477 6 18 8306 153573 (residue_even 304477 6 9 29955 8306 (residue_odd 304477 6 4 1296 29955 (residue_even 304477 6 2 36 1296 (residue_even 304477 6 1 6 36 (residue_odd 304477 6 0 1 6 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (6:ZMod 304477)^101492=(165897:ZMod 304477) := (residue_even 304477 6 50746 165898 165897 (residue_even 304477 6 25373 201425 165898 (residue_odd 304477 6 12686 201969 201425 (residue_even 304477 6 6343 27654 201969 (residue_odd 304477 6 3171 212448 27654 (residue_odd 304477 6 1585 273029 212448 (residue_odd 304477 6 792 196384 273029 (residue_even 304477 6 396 24957 196384 (residue_even 304477 6 198 37765 24957 (residue_even 304477 6 99 192502 37765 (residue_odd 304477 6 49 229894 192502 (residue_odd 304477 6 24 229992 229894 (residue_even 304477 6 12 76263 229992 (residue_even 304477 6 6 46656 76263 (residue_even 304477 6 3 216 46656 (residue_odd 304477 6 1 6 216 (residue_odd 304477 6 0 1 6 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort25373 : (6:ZMod 304477)^12=(76263:ZMod 304477) := (residue_even 304477 6 6 46656 76263 (residue_even 304477 6 3 216 46656 (residue_odd 304477 6 1 6 216 (residue_odd 304477 6 0 1 6 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 304477 6 [2, 2, 3, 25373] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_25373
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (6:ZMod 304477)^152238 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (6:ZMod 304477)^152238 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (6:ZMod 304477)^101492 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (6:ZMod 304477)^12 ≠ 1
      rw [hshort25373]
      decide +kernel
#check prime_304477

theorem prime_335117 : Nat.Prime 335117 := by
  have hmain : (2:ZMod 335117)^335116=1 := (residue_even 335117 2 167558 335116 1 (residue_even 335117 2 83779 161054 335116 (residue_odd 335117 2 41889 87031 161054 (residue_odd 335117 2 20944 244051 87031 (residue_even 335117 2 10472 268041 244051 (residue_even 335117 2 5236 85709 268041 (residue_even 335117 2 2618 8414 85709 (residue_even 335117 2 1309 113839 8414 (residue_odd 335117 2 654 81734 113839 (residue_even 335117 2 327 246142 81734 (residue_odd 335117 2 163 26969 246142 (residue_odd 335117 2 81 145815 26969 (residue_odd 335117 2 40 123350 145815 (residue_even 335117 2 20 43225 123350 (residue_even 335117 2 10 1024 43225 (residue_even 335117 2 5 32 1024 (residue_odd 335117 2 2 4 32 (residue_even 335117 2 1 2 4 (residue_odd 335117 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 335117)^167558=(335116:ZMod 335117) := (residue_even 335117 2 83779 161054 335116 (residue_odd 335117 2 41889 87031 161054 (residue_odd 335117 2 20944 244051 87031 (residue_even 335117 2 10472 268041 244051 (residue_even 335117 2 5236 85709 268041 (residue_even 335117 2 2618 8414 85709 (residue_even 335117 2 1309 113839 8414 (residue_odd 335117 2 654 81734 113839 (residue_even 335117 2 327 246142 81734 (residue_odd 335117 2 163 26969 246142 (residue_odd 335117 2 81 145815 26969 (residue_odd 335117 2 40 123350 145815 (residue_even 335117 2 20 43225 123350 (residue_even 335117 2 10 1024 43225 (residue_even 335117 2 5 32 1024 (residue_odd 335117 2 2 4 32 (residue_even 335117 2 1 2 4 (residue_odd 335117 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort199 : (2:ZMod 335117)^1684=(234658:ZMod 335117) := (residue_even 335117 2 842 158261 234658 (residue_even 335117 2 421 63782 158261 (residue_odd 335117 2 210 109075 63782 (residue_even 335117 2 105 235658 109075 (residue_odd 335117 2 52 220281 235658 (residue_even 335117 2 26 85464 220281 (residue_even 335117 2 13 8192 85464 (residue_odd 335117 2 6 64 8192 (residue_even 335117 2 3 8 64 (residue_odd 335117 2 1 2 8 (residue_odd 335117 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort421 : (2:ZMod 335117)^796=(250377:ZMod 335117) := (residue_even 335117 2 398 189319 250377 (residue_even 335117 2 199 183484 189319 (residue_odd 335117 2 99 76989 183484 (residue_odd 335117 2 49 153204 76989 (residue_odd 335117 2 24 21366 153204 (residue_even 335117 2 12 4096 21366 (residue_even 335117 2 6 64 4096 (residue_even 335117 2 3 8 64 (residue_odd 335117 2 1 2 8 (residue_odd 335117 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 335117 2 [2, 2, 199, 421] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_199
    · exact prime_421
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2:ZMod 335117)^167558 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 335117)^167558 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 335117)^1684 ≠ 1
      rw [hshort199]
      decide +kernel
    · change (2:ZMod 335117)^796 ≠ 1
      rw [hshort421]
      decide +kernel
#check prime_335117

theorem prime_465743 : Nat.Prime 465743 := by
  have hmain : (5:ZMod 465743)^465742=1 := (residue_even 465743 5 232871 465742 1 (residue_odd 465743 5 116435 452207 465742 (residue_odd 465743 5 58217 84815 452207 (residue_odd 465743 5 29108 74865 84815 (residue_even 465743 5 14554 169580 74865 (residue_even 465743 5 7277 135958 169580 (residue_odd 465743 5 3638 211392 135958 (residue_even 465743 5 1819 304442 211392 (residue_odd 465743 5 909 376458 304442 (residue_odd 465743 5 454 113170 376458 (residue_even 465743 5 227 170802 113170 (residue_odd 465743 5 113 155869 170802 (residue_odd 465743 5 56 402726 155869 (residue_even 465743 5 28 299440 402726 (residue_even 465743 5 14 419353 299440 (residue_even 465743 5 7 78125 419353 (residue_odd 465743 5 3 125 78125 (residue_odd 465743 5 1 5 125 (residue_odd 465743 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (5:ZMod 465743)^232871=(465742:ZMod 465743) := (residue_odd 465743 5 116435 452207 465742 (residue_odd 465743 5 58217 84815 452207 (residue_odd 465743 5 29108 74865 84815 (residue_even 465743 5 14554 169580 74865 (residue_even 465743 5 7277 135958 169580 (residue_odd 465743 5 3638 211392 135958 (residue_even 465743 5 1819 304442 211392 (residue_odd 465743 5 909 376458 304442 (residue_odd 465743 5 454 113170 376458 (residue_even 465743 5 227 170802 113170 (residue_odd 465743 5 113 155869 170802 (residue_odd 465743 5 56 402726 155869 (residue_even 465743 5 28 299440 402726 (residue_even 465743 5 14 419353 299440 (residue_even 465743 5 7 78125 419353 (residue_odd 465743 5 3 125 78125 (residue_odd 465743 5 1 5 125 (residue_odd 465743 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort232871 : (5:ZMod 465743)^2=(25:ZMod 465743) := (residue_even 465743 5 1 5 25 (residue_odd 465743 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 465743 5 [2, 232871] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_232871
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · change (5:ZMod 465743)^232871 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 465743)^2 ≠ 1
      rw [hshort232871]
      decide +kernel
#check prime_465743

theorem prime_859559 : Nat.Prime 859559 := by
  have hmain : (7:ZMod 859559)^859558=1 := (residue_even 859559 7 429779 859558 1 (residue_odd 859559 7 214889 534063 859558 (residue_odd 859559 7 107444 517593 534063 (residue_even 859559 7 53722 650118 517593 (residue_even 859559 7 26861 29300 650118 (residue_odd 859559 7 13430 478434 29300 (residue_even 859559 7 6715 218358 478434 (residue_odd 859559 7 3357 73055 218358 (residue_odd 859559 7 1678 281291 73055 (residue_even 859559 7 839 100828 281291 (residue_odd 859559 7 419 180813 100828 (residue_odd 859559 7 209 26331 180813 (residue_odd 859559 7 104 75681 26331 (residue_even 859559 7 52 517150 75681 (residue_even 859559 7 26 828454 517150 (residue_even 859559 7 13 379486 828454 (residue_odd 859559 7 6 117649 379486 (residue_even 859559 7 3 343 117649 (residue_odd 859559 7 1 7 343 (residue_odd 859559 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (7:ZMod 859559)^429779=(859558:ZMod 859559) := (residue_odd 859559 7 214889 534063 859558 (residue_odd 859559 7 107444 517593 534063 (residue_even 859559 7 53722 650118 517593 (residue_even 859559 7 26861 29300 650118 (residue_odd 859559 7 13430 478434 29300 (residue_even 859559 7 6715 218358 478434 (residue_odd 859559 7 3357 73055 218358 (residue_odd 859559 7 1678 281291 73055 (residue_even 859559 7 839 100828 281291 (residue_odd 859559 7 419 180813 100828 (residue_odd 859559 7 209 26331 180813 (residue_odd 859559 7 104 75681 26331 (residue_even 859559 7 52 517150 75681 (residue_even 859559 7 26 828454 517150 (residue_even 859559 7 13 379486 828454 (residue_odd 859559 7 6 117649 379486 (residue_even 859559 7 3 343 117649 (residue_odd 859559 7 1 7 343 (residue_odd 859559 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7 : (7:ZMod 859559)^122794=(24229:ZMod 859559) := (residue_even 859559 7 61397 699330 24229 (residue_odd 859559 7 30698 122014 699330 (residue_even 859559 7 15349 643706 122014 (residue_odd 859559 7 7674 778447 643706 (residue_even 859559 7 3837 162939 778447 (residue_odd 859559 7 1918 12713 162939 (residue_even 859559 7 959 720995 12713 (residue_odd 859559 7 479 60383 720995 (residue_odd 859559 7 239 191706 60383 (residue_odd 859559 7 119 685298 191706 (residue_odd 859559 7 59 109571 685298 (residue_odd 859559 7 29 505252 109571 (residue_odd 859559 7 14 77725 505252 (residue_even 859559 7 7 823543 77725 (residue_odd 859559 7 3 343 823543 (residue_odd 859559 7 1 7 343 (residue_odd 859559 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort179 : (7:ZMod 859559)^4802=(339183:ZMod 859559) := (residue_even 859559 7 2401 580867 339183 (residue_odd 859559 7 1200 762622 580867 (residue_even 859559 7 600 174373 762622 (residue_even 859559 7 300 316568 174373 (residue_even 859559 7 150 722519 316568 (residue_even 859559 7 75 32101 722519 (residue_odd 859559 7 37 534663 32101 (residue_odd 859559 7 18 93422 534663 (residue_even 859559 7 9 813893 93422 (residue_odd 859559 7 4 2401 813893 (residue_even 859559 7 2 49 2401 (residue_even 859559 7 1 7 49 (residue_odd 859559 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 859559 7 [2, 7, 7, 7, 7, 179] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_179
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7:ZMod 859559)^429779 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (7:ZMod 859559)^122794 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (7:ZMod 859559)^122794 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (7:ZMod 859559)^122794 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (7:ZMod 859559)^122794 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (7:ZMod 859559)^4802 ≠ 1
      rw [hshort179]
      decide +kernel
#check prime_859559

theorem prime_931487 : Nat.Prime 931487 := by
  have hmain : (5:ZMod 931487)^931486=1 := (residue_even 931487 5 465743 931486 1 (residue_odd 931487 5 232871 350369 931486 (residue_odd 931487 5 116435 704989 350369 (residue_odd 931487 5 58217 37847 704989 (residue_odd 931487 5 29108 273525 37847 (residue_even 931487 5 14554 822819 273525 (residue_even 931487 5 7277 580581 822819 (residue_odd 931487 5 3638 638023 580581 (residue_even 931487 5 1819 259820 638023 (residue_odd 931487 5 909 907845 259820 (residue_odd 931487 5 454 682190 907845 (residue_even 931487 5 227 917745 682190 (residue_odd 931487 5 113 590156 917745 (residue_odd 931487 5 56 272383 590156 (residue_even 931487 5 28 296795 272383 (residue_even 931487 5 14 412801 296795 (residue_even 931487 5 7 78125 412801 (residue_odd 931487 5 3 125 78125 (residue_odd 931487 5 1 5 125 (residue_odd 931487 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (5:ZMod 931487)^465743=(931486:ZMod 931487) := (residue_odd 931487 5 232871 350369 931486 (residue_odd 931487 5 116435 704989 350369 (residue_odd 931487 5 58217 37847 704989 (residue_odd 931487 5 29108 273525 37847 (residue_even 931487 5 14554 822819 273525 (residue_even 931487 5 7277 580581 822819 (residue_odd 931487 5 3638 638023 580581 (residue_even 931487 5 1819 259820 638023 (residue_odd 931487 5 909 907845 259820 (residue_odd 931487 5 454 682190 907845 (residue_even 931487 5 227 917745 682190 (residue_odd 931487 5 113 590156 917745 (residue_odd 931487 5 56 272383 590156 (residue_even 931487 5 28 296795 272383 (residue_even 931487 5 14 412801 296795 (residue_even 931487 5 7 78125 412801 (residue_odd 931487 5 3 125 78125 (residue_odd 931487 5 1 5 125 (residue_odd 931487 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort465743 : (5:ZMod 931487)^2=(25:ZMod 931487) := (residue_even 931487 5 1 5 25 (residue_odd 931487 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 931487 5 [2, 465743] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_465743
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · change (5:ZMod 931487)^465743 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 931487)^2 ≠ 1
      rw [hshort465743]
      decide +kernel
#check prime_931487

theorem prime_1113773 : Nat.Prime 1113773 := by
  have hmain : (2:ZMod 1113773)^1113772=1 := (residue_even 1113773 2 556886 1113772 1 (residue_even 1113773 2 278443 591573 1113772 (residue_odd 1113773 2 139221 817986 591573 (residue_odd 1113773 2 69610 926849 817986 (residue_even 1113773 2 34805 205726 926849 (residue_odd 1113773 2 17402 556269 205726 (residue_even 1113773 2 8701 976900 556269 (residue_odd 1113773 2 4350 96005 976900 (residue_even 1113773 2 2175 1108180 96005 (residue_odd 1113773 2 1087 604104 1108180 (residue_odd 1113773 2 543 152016 604104 (residue_odd 1113773 2 271 1022767 152016 (residue_odd 1113773 2 135 154684 1022767 (residue_odd 1113773 2 67 531529 154684 (residue_odd 1113773 2 33 517216 531529 (residue_odd 1113773 2 16 65536 517216 (residue_even 1113773 2 8 256 65536 (residue_even 1113773 2 4 16 256 (residue_even 1113773 2 2 4 16 (residue_even 1113773 2 1 2 4 (residue_odd 1113773 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 1113773)^556886=(1113772:ZMod 1113773) := (residue_even 1113773 2 278443 591573 1113772 (residue_odd 1113773 2 139221 817986 591573 (residue_odd 1113773 2 69610 926849 817986 (residue_even 1113773 2 34805 205726 926849 (residue_odd 1113773 2 17402 556269 205726 (residue_even 1113773 2 8701 976900 556269 (residue_odd 1113773 2 4350 96005 976900 (residue_even 1113773 2 2175 1108180 96005 (residue_odd 1113773 2 1087 604104 1108180 (residue_odd 1113773 2 543 152016 604104 (residue_odd 1113773 2 271 1022767 152016 (residue_odd 1113773 2 135 154684 1022767 (residue_odd 1113773 2 67 531529 154684 (residue_odd 1113773 2 33 517216 531529 (residue_odd 1113773 2 16 65536 517216 (residue_even 1113773 2 8 256 65536 (residue_even 1113773 2 4 16 256 (residue_even 1113773 2 2 4 16 (residue_even 1113773 2 1 2 4 (residue_odd 1113773 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort11 : (2:ZMod 1113773)^101252=(1098731:ZMod 1113773) := (residue_even 1113773 2 50626 552505 1098731 (residue_even 1113773 2 25313 937834 552505 (residue_odd 1113773 2 12656 556022 937834 (residue_even 1113773 2 6328 903245 556022 (residue_even 1113773 2 3164 599743 903245 (residue_even 1113773 2 1582 150770 599743 (residue_even 1113773 2 791 772291 150770 (residue_odd 1113773 2 395 1014156 772291 (residue_odd 1113773 2 197 566542 1014156 (residue_odd 1113773 2 98 121532 566542 (residue_even 1113773 2 49 814067 121532 (residue_odd 1113773 2 24 70621 814067 (residue_even 1113773 2 12 4096 70621 (residue_even 1113773 2 6 64 4096 (residue_even 1113773 2 3 8 64 (residue_odd 1113773 2 1 2 8 (residue_odd 1113773 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort17 : (2:ZMod 1113773)^65516=(741717:ZMod 1113773) := (residue_even 1113773 2 32758 779441 741717 (residue_even 1113773 2 16379 182551 779441 (residue_odd 1113773 2 8189 62289 182551 (residue_odd 1113773 2 4094 1021464 62289 (residue_even 1113773 2 2047 305663 1021464 (residue_odd 1113773 2 1023 51265 305663 (residue_odd 1113773 2 511 206727 51265 (residue_odd 1113773 2 255 797090 206727 (residue_odd 1113773 2 127 366061 797090 (residue_odd 1113773 2 63 242053 366061 (residue_odd 1113773 2 31 129304 242053 (residue_odd 1113773 2 15 32768 129304 (residue_odd 1113773 2 7 128 32768 (residue_odd 1113773 2 3 8 128 (residue_odd 1113773 2 1 2 8 (residue_odd 1113773 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort1489 : (2:ZMod 1113773)^748=(767918:ZMod 1113773) := (residue_even 1113773 2 374 241839 767918 (residue_even 1113773 2 187 829357 241839 (residue_odd 1113773 2 93 699906 829357 (residue_odd 1113773 2 46 240980 699906 (residue_even 1113773 2 23 592197 240980 (residue_odd 1113773 2 11 2048 592197 (residue_odd 1113773 2 5 32 2048 (residue_odd 1113773 2 2 4 32 (residue_even 1113773 2 1 2 4 (residue_odd 1113773 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 1113773 2 [2, 2, 11, 17, 1489] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_1489
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2:ZMod 1113773)^556886 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 1113773)^556886 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 1113773)^101252 ≠ 1
      rw [hshort11]
      decide +kernel
    · change (2:ZMod 1113773)^65516 ≠ 1
      rw [hshort17]
      decide +kernel
    · change (2:ZMod 1113773)^748 ≠ 1
      rw [hshort1489]
      decide +kernel
#check prime_1113773

theorem prime_2312341 : Nat.Prime 2312341 := by
  have hmain : (13:ZMod 2312341)^2312340=1 := (residue_even 2312341 13 1156170 2312340 1 (residue_even 2312341 13 578085 728100 2312340 (residue_odd 2312341 13 289042 1639642 728100 (residue_even 2312341 13 144521 1589176 1639642 (residue_odd 2312341 13 72260 2301209 1589176 (residue_even 2312341 13 36130 2173371 2301209 (residue_even 2312341 13 18065 584024 2173371 (residue_odd 2312341 13 9032 911268 584024 (residue_even 2312341 13 4516 1329147 911268 (residue_even 2312341 13 2258 428201 1329147 (residue_even 2312341 13 1129 2294401 428201 (residue_odd 2312341 13 564 1129343 2294401 (residue_even 2312341 13 282 164014 1129343 (residue_even 2312341 13 141 554168 164014 (residue_odd 2312341 13 70 1204755 554168 (residue_even 2312341 13 35 751210 1204755 (residue_odd 2312341 13 17 507155 751210 (residue_odd 2312341 13 8 1786689 507155 (residue_even 2312341 13 4 28561 1786689 (residue_even 2312341 13 2 169 28561 (residue_even 2312341 13 1 13 169 (residue_odd 2312341 13 0 1 13 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (13:ZMod 2312341)^1156170=(2312340:ZMod 2312341) := (residue_even 2312341 13 578085 728100 2312340 (residue_odd 2312341 13 289042 1639642 728100 (residue_even 2312341 13 144521 1589176 1639642 (residue_odd 2312341 13 72260 2301209 1589176 (residue_even 2312341 13 36130 2173371 2301209 (residue_even 2312341 13 18065 584024 2173371 (residue_odd 2312341 13 9032 911268 584024 (residue_even 2312341 13 4516 1329147 911268 (residue_even 2312341 13 2258 428201 1329147 (residue_even 2312341 13 1129 2294401 428201 (residue_odd 2312341 13 564 1129343 2294401 (residue_even 2312341 13 282 164014 1129343 (residue_even 2312341 13 141 554168 164014 (residue_odd 2312341 13 70 1204755 554168 (residue_even 2312341 13 35 751210 1204755 (residue_odd 2312341 13 17 507155 751210 (residue_odd 2312341 13 8 1786689 507155 (residue_even 2312341 13 4 28561 1786689 (residue_even 2312341 13 2 169 28561 (residue_even 2312341 13 1 13 169 (residue_odd 2312341 13 0 1 13 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (13:ZMod 2312341)^770780=(34374:ZMod 2312341) := (residue_even 2312341 13 385390 34375 34374 (residue_even 2312341 13 192695 1069584 34375 (residue_odd 2312341 13 96347 1258988 1069584 (residue_odd 2312341 13 48173 1282863 1258988 (residue_odd 2312341 13 24086 1907246 1282863 (residue_even 2312341 13 12043 21006 1907246 (residue_odd 2312341 13 6021 1066305 21006 (residue_odd 2312341 13 3010 1342426 1066305 (residue_even 2312341 13 1505 594666 1342426 (residue_odd 2312341 13 752 1649624 594666 (residue_even 2312341 13 376 1632526 1649624 (residue_even 2312341 13 188 198958 1632526 (residue_even 2312341 13 94 1530931 198958 (residue_even 2312341 13 47 2095840 1530931 (residue_odd 2312341 13 23 1329814 2095840 (residue_odd 2312341 13 11 1313056 1329814 (residue_odd 2312341 13 5 371293 1313056 (residue_odd 2312341 13 2 169 371293 (residue_even 2312341 13 1 13 169 (residue_odd 2312341 13 0 1 13 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (13:ZMod 2312341)^462468=(2263711:ZMod 2312341) := (residue_even 2312341 13 231234 802717 2263711 (residue_even 2312341 13 115617 1570551 802717 (residue_odd 2312341 13 57808 1045661 1570551 (residue_even 2312341 13 28904 149769 1045661 (residue_even 2312341 13 14452 2311954 149769 (residue_even 2312341 13 7226 2064785 2311954 (residue_even 2312341 13 3613 1892579 2064785 (residue_odd 2312341 13 1806 2306845 1892579 (residue_even 2312341 13 903 1225643 2306845 (residue_odd 2312341 13 451 2065495 1225643 (residue_odd 2312341 13 225 1928407 2065495 (residue_odd 2312341 13 112 1650030 1928407 (residue_even 2312341 13 56 116948 1650030 (residue_even 2312341 13 28 1080454 116948 (residue_even 2312341 13 14 1294805 1080454 (residue_even 2312341 13 7 315310 1294805 (residue_odd 2312341 13 3 2197 315310 (residue_odd 2312341 13 1 13 2197 (residue_odd 2312341 13 0 1 13 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort17 : (13:ZMod 2312341)^136020=(1120100:ZMod 2312341) := (residue_even 2312341 13 68010 397121 1120100 (residue_even 2312341 13 34005 2298473 397121 (residue_odd 2312341 13 17002 45699 2298473 (residue_even 2312341 13 8501 1853970 45699 (residue_odd 2312341 13 4250 736952 1853970 (residue_even 2312341 13 2125 2257994 736952 (residue_odd 2312341 13 1062 465850 2257994 (residue_even 2312341 13 531 1766478 465850 (residue_odd 2312341 13 265 1520121 1766478 (residue_odd 2312341 13 132 214453 1520121 (residue_even 2312341 13 66 813948 214453 (residue_even 2312341 13 33 1591614 813948 (residue_odd 2312341 13 16 1461991 1591614 (residue_even 2312341 13 8 1786689 1461991 (residue_even 2312341 13 4 28561 1786689 (residue_even 2312341 13 2 169 28561 (residue_even 2312341 13 1 13 169 (residue_odd 2312341 13 0 1 13 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2267 : (13:ZMod 2312341)^1020=(2038625:ZMod 2312341) := (residue_even 2312341 13 510 2263850 2038625 (residue_even 2312341 13 255 569716 2263850 (residue_odd 2312341 13 127 1072815 569716 (residue_odd 2312341 13 63 2284294 1072815 (residue_odd 2312341 13 31 1295572 2284294 (residue_odd 2312341 13 15 646078 1295572 (residue_odd 2312341 13 7 315310 646078 (residue_odd 2312341 13 3 2197 315310 (residue_odd 2312341 13 1 13 2197 (residue_odd 2312341 13 0 1 13 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 2312341 13 [2, 2, 3, 5, 17, 2267] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_2267
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (13:ZMod 2312341)^1156170 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (13:ZMod 2312341)^1156170 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (13:ZMod 2312341)^770780 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (13:ZMod 2312341)^462468 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (13:ZMod 2312341)^136020 ≠ 1
      rw [hshort17]
      decide +kernel
    · change (13:ZMod 2312341)^1020 ≠ 1
      rw [hshort2267]
      decide +kernel
#check prime_2312341

theorem prime_3504979 : Nat.Prime 3504979 := by
  have hmain : (2:ZMod 3504979)^3504978=1 := (residue_even 3504979 2 1752489 3504978 1 (residue_odd 3504979 2 876244 906327 3504978 (residue_even 3504979 2 438122 821121 906327 (residue_even 3504979 2 219061 1849155 821121 (residue_odd 3504979 2 109530 1354681 1849155 (residue_even 3504979 2 54765 2522209 1354681 (residue_odd 3504979 2 27382 1926405 2522209 (residue_even 3504979 2 13691 1158480 1926405 (residue_odd 3504979 2 6845 1161009 1158480 (residue_odd 3504979 2 3422 54443 1161009 (residue_even 3504979 2 1711 1977661 54443 (residue_odd 3504979 2 855 1030206 1977661 (residue_odd 3504979 2 427 1842507 1030206 (residue_odd 3504979 2 213 1708245 1842507 (residue_odd 3504979 2 106 512875 1708245 (residue_even 3504979 2 53 3495406 512875 (residue_odd 3504979 2 26 514263 3495406 (residue_even 3504979 2 13 8192 514263 (residue_odd 3504979 2 6 64 8192 (residue_even 3504979 2 3 8 64 (residue_odd 3504979 2 1 2 8 (residue_odd 3504979 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 3504979)^1752489=(3504978:ZMod 3504979) := (residue_odd 3504979 2 876244 906327 3504978 (residue_even 3504979 2 438122 821121 906327 (residue_even 3504979 2 219061 1849155 821121 (residue_odd 3504979 2 109530 1354681 1849155 (residue_even 3504979 2 54765 2522209 1354681 (residue_odd 3504979 2 27382 1926405 2522209 (residue_even 3504979 2 13691 1158480 1926405 (residue_odd 3504979 2 6845 1161009 1158480 (residue_odd 3504979 2 3422 54443 1161009 (residue_even 3504979 2 1711 1977661 54443 (residue_odd 3504979 2 855 1030206 1977661 (residue_odd 3504979 2 427 1842507 1030206 (residue_odd 3504979 2 213 1708245 1842507 (residue_odd 3504979 2 106 512875 1708245 (residue_even 3504979 2 53 3495406 512875 (residue_odd 3504979 2 26 514263 3495406 (residue_even 3504979 2 13 8192 514263 (residue_odd 3504979 2 6 64 8192 (residue_even 3504979 2 3 8 64 (residue_odd 3504979 2 1 2 8 (residue_odd 3504979 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (2:ZMod 3504979)^1168326=(2528675:ZMod 3504979) := (residue_even 3504979 2 584163 2528676 2528675 (residue_odd 3504979 2 292081 1201963 2528676 (residue_odd 3504979 2 146040 1587395 1201963 (residue_even 3504979 2 73020 1389560 1587395 (residue_even 3504979 2 36510 110130 1389560 (residue_even 3504979 2 18255 178534 110130 (residue_odd 3504979 2 9127 3146804 178534 (residue_odd 3504979 2 4563 1620357 3146804 (residue_odd 3504979 2 2281 1674677 1620357 (residue_odd 3504979 2 1140 2138842 1674677 (residue_even 3504979 2 570 430200 2138842 (residue_even 3504979 2 285 2765905 430200 (residue_odd 3504979 2 142 2256186 2765905 (residue_even 3504979 2 71 60452 2256186 (residue_odd 3504979 2 35 429231 60452 (residue_odd 3504979 2 17 131072 429231 (residue_odd 3504979 2 8 256 131072 (residue_even 3504979 2 4 16 256 (residue_even 3504979 2 2 4 16 (residue_even 3504979 2 1 2 4 (residue_odd 3504979 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort47 : (2:ZMod 3504979)^74574=(3342738:ZMod 3504979) := (residue_even 3504979 2 37287 331932 3342738 (residue_odd 3504979 2 18643 36014 331932 (residue_odd 3504979 2 9321 3408731 36014 (residue_odd 3504979 2 4660 12833 3408731 (residue_even 3504979 2 2330 1100995 12833 (residue_even 3504979 2 1165 901812 1100995 (residue_odd 3504979 2 582 2599742 901812 (residue_even 3504979 2 291 1768970 2599742 (residue_odd 3504979 2 145 524593 1768970 (residue_odd 3504979 2 72 120904 524593 (residue_even 3504979 2 36 858462 120904 (residue_even 3504979 2 18 262144 858462 (residue_even 3504979 2 9 512 262144 (residue_odd 3504979 2 4 16 512 (residue_even 3504979 2 2 4 16 (residue_even 3504979 2 1 2 4 (residue_odd 3504979 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort1381 : (2:ZMod 3504979)^2538=(2002093:ZMod 3504979) := (residue_even 3504979 2 1269 3455144 2002093 (residue_odd 3504979 2 634 2515346 3455144 (residue_even 3504979 2 317 2024639 2515346 (residue_odd 3504979 2 158 361602 2024639 (residue_even 3504979 2 79 1455796 361602 (residue_odd 3504979 2 39 3362717 1455796 (residue_odd 3504979 2 19 524288 3362717 (residue_odd 3504979 2 9 512 524288 (residue_odd 3504979 2 4 16 512 (residue_even 3504979 2 2 4 16 (residue_even 3504979 2 1 2 4 (residue_odd 3504979 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 3504979 2 [2, 3, 3, 3, 47, 1381] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_47
    · exact prime_1381
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2:ZMod 3504979)^1752489 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 3504979)^1168326 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (2:ZMod 3504979)^1168326 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (2:ZMod 3504979)^1168326 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (2:ZMod 3504979)^74574 ≠ 1
      rw [hshort47]
      decide +kernel
    · change (2:ZMod 3504979)^2538 ≠ 1
      rw [hshort1381]
      decide +kernel
#check prime_3504979

theorem prime_4803581 : Nat.Prime 4803581 := by
  have hmain : (2:ZMod 4803581)^4803580=1 := (residue_even 4803581 2 2401790 4803580 1 (residue_even 4803581 2 1200895 1770928 4803580 (residue_odd 4803581 2 600447 3287255 1770928 (residue_odd 4803581 2 300223 1073934 3287255 (residue_odd 4803581 2 150111 2694942 1073934 (residue_odd 4803581 2 75055 4041909 2694942 (residue_odd 4803581 2 37527 1476456 4041909 (residue_odd 4803581 2 18763 391256 1476456 (residue_odd 4803581 2 9381 3681750 391256 (residue_odd 4803581 2 4690 4713364 3681750 (residue_even 4803581 2 2345 460707 4713364 (residue_odd 4803581 2 1172 3341989 460707 (residue_even 4803581 2 586 1788234 3341989 (residue_even 4803581 2 293 1041251 1788234 (residue_odd 4803581 2 146 1482757 1041251 (residue_even 4803581 2 73 2171812 1482757 (residue_odd 4803581 2 36 4250531 2171812 (residue_even 4803581 2 18 262144 4250531 (residue_even 4803581 2 9 512 262144 (residue_odd 4803581 2 4 16 512 (residue_even 4803581 2 2 4 16 (residue_even 4803581 2 1 2 4 (residue_odd 4803581 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 4803581)^2401790=(4803580:ZMod 4803581) := (residue_even 4803581 2 1200895 1770928 4803580 (residue_odd 4803581 2 600447 3287255 1770928 (residue_odd 4803581 2 300223 1073934 3287255 (residue_odd 4803581 2 150111 2694942 1073934 (residue_odd 4803581 2 75055 4041909 2694942 (residue_odd 4803581 2 37527 1476456 4041909 (residue_odd 4803581 2 18763 391256 1476456 (residue_odd 4803581 2 9381 3681750 391256 (residue_odd 4803581 2 4690 4713364 3681750 (residue_even 4803581 2 2345 460707 4713364 (residue_odd 4803581 2 1172 3341989 460707 (residue_even 4803581 2 586 1788234 3341989 (residue_even 4803581 2 293 1041251 1788234 (residue_odd 4803581 2 146 1482757 1041251 (residue_even 4803581 2 73 2171812 1482757 (residue_odd 4803581 2 36 4250531 2171812 (residue_even 4803581 2 18 262144 4250531 (residue_even 4803581 2 9 512 262144 (residue_odd 4803581 2 4 16 512 (residue_even 4803581 2 2 4 16 (residue_even 4803581 2 1 2 4 (residue_odd 4803581 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (2:ZMod 4803581)^960716=(1592037:ZMod 4803581) := (residue_even 4803581 2 480358 1899136 1592037 (residue_even 4803581 2 240179 4345937 1899136 (residue_odd 4803581 2 120089 3308223 4345937 (residue_odd 4803581 2 60044 3128050 3308223 (residue_even 4803581 2 30022 2204465 3128050 (residue_even 4803581 2 15011 347228 2204465 (residue_odd 4803581 2 7505 1557510 347228 (residue_odd 4803581 2 3752 1541450 1557510 (residue_even 4803581 2 1876 4040721 1541450 (residue_even 4803581 2 938 2477304 4040721 (residue_even 4803581 2 469 4422164 2477304 (residue_odd 4803581 2 234 1633924 4422164 (residue_even 4803581 2 117 4205372 1633924 (residue_odd 4803581 2 58 3848443 4205372 (residue_even 4803581 2 29 3673421 3848443 (residue_odd 4803581 2 14 16384 3673421 (residue_even 4803581 2 7 128 16384 (residue_odd 4803581 2 3 8 128 (residue_odd 4803581 2 1 2 8 (residue_odd 4803581 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort19 : (2:ZMod 4803581)^252820=(3496931:ZMod 4803581) := (residue_even 4803581 2 126410 850537 3496931 (residue_even 4803581 2 63205 3452678 850537 (residue_odd 4803581 2 31602 4611230 3452678 (residue_even 4803581 2 15801 201434 4611230 (residue_odd 4803581 2 7900 4753028 201434 (residue_even 4803581 2 3950 3248250 4753028 (residue_even 4803581 2 1975 2048756 3248250 (residue_odd 4803581 2 987 1275864 2048756 (residue_odd 4803581 2 493 3855564 1275864 (residue_odd 4803581 2 246 1164371 3855564 (residue_even 4803581 2 123 143272 1164371 (residue_odd 4803581 2 61 1966058 143272 (residue_odd 4803581 2 30 2543261 1966058 (residue_even 4803581 2 15 32768 2543261 (residue_odd 4803581 2 7 128 32768 (residue_odd 4803581 2 3 8 128 (residue_odd 4803581 2 1 2 8 (residue_odd 4803581 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort12641 : (2:ZMod 4803581)^380=(2153213:ZMod 4803581) := (residue_even 4803581 2 190 3050457 2153213 (residue_even 4803581 2 95 2554565 3050457 (residue_odd 4803581 2 47 998716 2554565 (residue_odd 4803581 2 23 3585027 998716 (residue_odd 4803581 2 11 2048 3585027 (residue_odd 4803581 2 5 32 2048 (residue_odd 4803581 2 2 4 32 (residue_even 4803581 2 1 2 4 (residue_odd 4803581 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 4803581 2 [2, 2, 5, 19, 12641] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_12641
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2:ZMod 4803581)^2401790 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 4803581)^2401790 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 4803581)^960716 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (2:ZMod 4803581)^252820 ≠ 1
      rw [hshort19]
      decide +kernel
    · change (2:ZMod 4803581)^380 ≠ 1
      rw [hshort12641]
      decide +kernel
#check prime_4803581

theorem prime_8435729 : Nat.Prime 8435729 := by
  have hmain : (3:ZMod 8435729)^8435728=1 := (residue_even 8435729 3 4217864 8435728 1 (residue_even 8435729 3 2108932 8136784 8435728 (residue_even 8435729 3 1054466 2597266 8136784 (residue_even 8435729 3 527233 415144 2597266 (residue_odd 8435729 3 263616 4768510 415144 (residue_even 8435729 3 131808 1316511 4768510 (residue_even 8435729 3 65904 5881781 1316511 (residue_even 8435729 3 32952 724251 5881781 (residue_even 8435729 3 16476 3950068 724251 (residue_even 8435729 3 8238 7398926 3950068 (residue_even 8435729 3 4119 7698736 7398926 (residue_odd 8435729 3 2059 3210793 7698736 (residue_odd 8435729 3 1029 5969097 3210793 (residue_odd 8435729 3 514 6137801 5969097 (residue_even 8435729 3 257 2179826 6137801 (residue_odd 8435729 3 128 37730 2179826 (residue_even 8435729 3 64 3533550 37730 (residue_even 8435729 3 32 705935 3533550 (residue_even 8435729 3 16 868076 705935 (residue_even 8435729 3 8 6561 868076 (residue_even 8435729 3 4 81 6561 (residue_even 8435729 3 2 9 81 (residue_even 8435729 3 1 3 9 (residue_odd 8435729 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 8435729)^4217864=(8435728:ZMod 8435729) := (residue_even 8435729 3 2108932 8136784 8435728 (residue_even 8435729 3 1054466 2597266 8136784 (residue_even 8435729 3 527233 415144 2597266 (residue_odd 8435729 3 263616 4768510 415144 (residue_even 8435729 3 131808 1316511 4768510 (residue_even 8435729 3 65904 5881781 1316511 (residue_even 8435729 3 32952 724251 5881781 (residue_even 8435729 3 16476 3950068 724251 (residue_even 8435729 3 8238 7398926 3950068 (residue_even 8435729 3 4119 7698736 7398926 (residue_odd 8435729 3 2059 3210793 7698736 (residue_odd 8435729 3 1029 5969097 3210793 (residue_odd 8435729 3 514 6137801 5969097 (residue_even 8435729 3 257 2179826 6137801 (residue_odd 8435729 3 128 37730 2179826 (residue_even 8435729 3 64 3533550 37730 (residue_even 8435729 3 32 705935 3533550 (residue_even 8435729 3 16 868076 705935 (residue_even 8435729 3 8 6561 868076 (residue_even 8435729 3 4 81 6561 (residue_even 8435729 3 2 9 81 (residue_even 8435729 3 1 3 9 (residue_odd 8435729 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7 : (3:ZMod 8435729)^1205104=(5516337:ZMod 8435729) := (residue_even 8435729 3 602552 1934770 5516337 (residue_even 8435729 3 301276 3673700 1934770 (residue_even 8435729 3 150638 4596341 3673700 (residue_even 8435729 3 75319 5256506 4596341 (residue_odd 8435729 3 37659 5473645 5256506 (residue_odd 8435729 3 18829 4945544 5473645 (residue_odd 8435729 3 9414 3822167 4945544 (residue_even 8435729 3 4707 3986826 3822167 (residue_odd 8435729 3 2353 2209176 3986826 (residue_odd 8435729 3 1176 709497 2209176 (residue_even 8435729 3 588 878326 709497 (residue_even 8435729 3 294 4820549 878326 (residue_even 8435729 3 147 230890 4820549 (residue_odd 8435729 3 73 6714774 230890 (residue_odd 8435729 3 36 6566361 6714774 (residue_even 8435729 3 18 7812684 6566361 (residue_even 8435729 3 9 19683 7812684 (residue_odd 8435729 3 4 81 19683 (residue_even 8435729 3 2 9 81 (residue_even 8435729 3 1 3 9 (residue_odd 8435729 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort109 : (3:ZMod 8435729)^77392=(4248322:ZMod 8435729) := (residue_even 8435729 3 38696 6521200 4248322 (residue_even 8435729 3 19348 7199294 6521200 (residue_even 8435729 3 9674 794960 7199294 (residue_even 8435729 3 4837 6971984 794960 (residue_odd 8435729 3 2418 4344172 6971984 (residue_even 8435729 3 1209 4244605 4344172 (residue_odd 8435729 3 604 7226569 4244605 (residue_even 8435729 3 302 2073968 7226569 (residue_even 8435729 3 151 1830632 2073968 (residue_odd 8435729 3 75 1382863 1830632 (residue_odd 8435729 3 37 2827625 1382863 (residue_odd 8435729 3 18 7812684 2827625 (residue_even 8435729 3 9 19683 7812684 (residue_odd 8435729 3 4 81 19683 (residue_even 8435729 3 2 9 81 (residue_even 8435729 3 1 3 9 (residue_odd 8435729 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort691 : (3:ZMod 8435729)^12208=(5299098:ZMod 8435729) := (residue_even 8435729 3 6104 2982511 5299098 (residue_even 8435729 3 3052 6926303 2982511 (residue_even 8435729 3 1526 2805175 6926303 (residue_even 8435729 3 763 6818585 2805175 (residue_odd 8435729 3 381 7871514 6818585 (residue_odd 8435729 3 190 3098619 7871514 (residue_even 8435729 3 95 1039407 3098619 (residue_odd 8435729 3 47 44528 1039407 (residue_odd 8435729 3 23 443187 44528 (residue_odd 8435729 3 11 177147 443187 (residue_odd 8435729 3 5 243 177147 (residue_odd 8435729 3 2 9 243 (residue_even 8435729 3 1 3 9 (residue_odd 8435729 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 8435729 3 [2, 2, 2, 2, 7, 109, 691] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_109
    · exact prime_691
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3:ZMod 8435729)^4217864 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 8435729)^4217864 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 8435729)^4217864 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 8435729)^4217864 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 8435729)^1205104 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (3:ZMod 8435729)^77392 ≠ 1
      rw [hshort109]
      decide +kernel
    · change (3:ZMod 8435729)^12208 ≠ 1
      rw [hshort691]
      decide +kernel
#check prime_8435729

theorem prime_15097993 : Nat.Prime 15097993 := by
  have hmain : (5:ZMod 15097993)^15097992=1 := (residue_even 15097993 5 7548996 15097992 1 (residue_even 15097993 5 3774498 3896079 15097992 (residue_even 15097993 5 1887249 1822884 3896079 (residue_odd 15097993 5 943624 13832288 1822884 (residue_even 15097993 5 471812 8586311 13832288 (residue_even 15097993 5 235906 6473602 8586311 (residue_even 15097993 5 117953 12360404 6473602 (residue_odd 15097993 5 58976 1617403 12360404 (residue_even 15097993 5 29488 1719559 1617403 (residue_even 15097993 5 14744 6424171 1719559 (residue_even 15097993 5 7372 10315869 6424171 (residue_even 15097993 5 3686 6072433 10315869 (residue_even 15097993 5 1843 12483508 6072433 (residue_odd 15097993 5 921 568761 12483508 (residue_odd 15097993 5 460 7275044 568761 (residue_even 15097993 5 230 1564144 7275044 (residue_even 15097993 5 115 4919477 1564144 (residue_odd 15097993 5 57 10192215 4919477 (residue_odd 15097993 5 28 4471126 10192215 (residue_even 15097993 5 14 3926453 4471126 (residue_even 15097993 5 7 78125 3926453 (residue_odd 15097993 5 3 125 78125 (residue_odd 15097993 5 1 5 125 (residue_odd 15097993 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (5:ZMod 15097993)^7548996=(15097992:ZMod 15097993) := (residue_even 15097993 5 3774498 3896079 15097992 (residue_even 15097993 5 1887249 1822884 3896079 (residue_odd 15097993 5 943624 13832288 1822884 (residue_even 15097993 5 471812 8586311 13832288 (residue_even 15097993 5 235906 6473602 8586311 (residue_even 15097993 5 117953 12360404 6473602 (residue_odd 15097993 5 58976 1617403 12360404 (residue_even 15097993 5 29488 1719559 1617403 (residue_even 15097993 5 14744 6424171 1719559 (residue_even 15097993 5 7372 10315869 6424171 (residue_even 15097993 5 3686 6072433 10315869 (residue_even 15097993 5 1843 12483508 6072433 (residue_odd 15097993 5 921 568761 12483508 (residue_odd 15097993 5 460 7275044 568761 (residue_even 15097993 5 230 1564144 7275044 (residue_even 15097993 5 115 4919477 1564144 (residue_odd 15097993 5 57 10192215 4919477 (residue_odd 15097993 5 28 4471126 10192215 (residue_even 15097993 5 14 3926453 4471126 (residue_even 15097993 5 7 78125 3926453 (residue_odd 15097993 5 3 125 78125 (residue_odd 15097993 5 1 5 125 (residue_odd 15097993 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (5:ZMod 15097993)^5032664=(8622071:ZMod 15097993) := (residue_even 15097993 5 2516332 8622072 8622071 (residue_even 15097993 5 1258166 9765741 8622072 (residue_even 15097993 5 629083 6873996 9765741 (residue_odd 15097993 5 314541 7325990 6873996 (residue_odd 15097993 5 157270 7233846 7325990 (residue_even 15097993 5 78635 9352008 7233846 (residue_odd 15097993 5 39317 6561904 9352008 (residue_odd 15097993 5 19658 4679659 6561904 (residue_even 15097993 5 9829 11530269 4679659 (residue_odd 15097993 5 4914 7792950 11530269 (residue_even 15097993 5 2457 14625567 7792950 (residue_odd 15097993 5 1228 3550074 14625567 (residue_even 15097993 5 614 6916578 3550074 (residue_even 15097993 5 307 12102403 6916578 (residue_odd 15097993 5 153 13274986 12102403 (residue_odd 15097993 5 76 4155523 13274986 (residue_even 15097993 5 38 4479722 4155523 (residue_even 15097993 5 19 10595309 4479722 (residue_odd 15097993 5 9 1953125 10595309 (residue_odd 15097993 5 4 625 1953125 (residue_even 15097993 5 2 25 625 (residue_even 15097993 5 1 5 25 (residue_odd 15097993 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7 : (5:ZMod 15097993)^2156856=(4306562:ZMod 15097993) := (residue_even 15097993 5 1078428 13581910 4306562 (residue_even 15097993 5 539214 11318052 13581910 (residue_even 15097993 5 269607 5095100 11318052 (residue_odd 15097993 5 134803 9659705 5095100 (residue_odd 15097993 5 67401 11976754 9659705 (residue_odd 15097993 5 33700 1955574 11976754 (residue_even 15097993 5 16850 8256353 1955574 (residue_even 15097993 5 8425 14448043 8256353 (residue_odd 15097993 5 4212 13002505 14448043 (residue_even 15097993 5 2106 9112347 13002505 (residue_even 15097993 5 1053 2417959 9112347 (residue_odd 15097993 5 526 7452583 2417959 (residue_even 15097993 5 263 11574983 7452583 (residue_odd 15097993 5 131 4500812 11574983 (residue_odd 15097993 5 65 8328268 4500812 (residue_odd 15097993 5 32 1325045 8328268 (residue_even 15097993 5 16 7573367 1325045 (residue_even 15097993 5 8 390625 7573367 (residue_even 15097993 5 4 625 390625 (residue_even 15097993 5 2 25 625 (residue_even 15097993 5 1 5 25 (residue_odd 15097993 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort13 : (5:ZMod 15097993)^1161384=(2281485:ZMod 15097993) := (residue_even 15097993 5 580692 12065583 2281485 (residue_even 15097993 5 290346 14291489 12065583 (residue_even 15097993 5 145173 6524106 14291489 (residue_odd 15097993 5 72586 11172068 6524106 (residue_even 15097993 5 36293 8945284 11172068 (residue_odd 15097993 5 18146 14604191 8945284 (residue_even 15097993 5 9073 9026696 14604191 (residue_odd 15097993 5 4536 13621267 9026696 (residue_even 15097993 5 2268 13131727 13621267 (residue_even 15097993 5 1134 4254280 13131727 (residue_even 15097993 5 567 9030147 4254280 (residue_odd 15097993 5 283 7561629 9030147 (residue_odd 15097993 5 141 10259879 7561629 (residue_odd 15097993 5 70 11995561 10259879 (residue_even 15097993 5 35 14650695 11995561 (residue_odd 15097993 5 17 7670849 14650695 (residue_odd 15097993 5 8 390625 7670849 (residue_even 15097993 5 4 625 390625 (residue_even 15097993 5 2 25 625 (residue_even 15097993 5 1 5 25 (residue_odd 15097993 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort31 : (5:ZMod 15097993)^487032=(9321065:ZMod 15097993) := (residue_even 15097993 5 243516 13401654 9321065 (residue_even 15097993 5 121758 6743454 13401654 (residue_even 15097993 5 60879 2655084 6743454 (residue_odd 15097993 5 30439 10189032 2655084 (residue_odd 15097993 5 15219 9270168 10189032 (residue_odd 15097993 5 7609 12859809 9270168 (residue_odd 15097993 5 3804 8143328 12859809 (residue_even 15097993 5 1902 8742663 8143328 (residue_even 15097993 5 951 703946 8742663 (residue_odd 15097993 5 475 12223995 703946 (residue_odd 15097993 5 237 10692651 12223995 (residue_odd 15097993 5 118 11014905 10692651 (residue_even 15097993 5 59 13237487 11014905 (residue_odd 15097993 5 29 7257637 13237487 (residue_odd 15097993 5 14 3926453 7257637 (residue_even 15097993 5 7 78125 3926453 (residue_odd 15097993 5 3 125 78125 (residue_odd 15097993 5 1 5 125 (residue_odd 15097993 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort223 : (5:ZMod 15097993)^67704=(14239291:ZMod 15097993) := (residue_even 15097993 5 33852 720820 14239291 (residue_even 15097993 5 16926 398783 720820 (residue_even 15097993 5 8463 7342171 398783 (residue_odd 15097993 5 4231 10740358 7342171 (residue_odd 15097993 5 2115 8389989 10740358 (residue_odd 15097993 5 1057 1425075 8389989 (residue_odd 15097993 5 528 5138659 1425075 (residue_even 15097993 5 264 12580936 5138659 (residue_even 15097993 5 132 7406067 12580936 (residue_even 15097993 5 66 11445354 7406067 (residue_even 15097993 5 33 6625225 11445354 (residue_odd 15097993 5 16 7573367 6625225 (residue_even 15097993 5 8 390625 7573367 (residue_even 15097993 5 4 625 390625 (residue_even 15097993 5 2 25 625 (residue_even 15097993 5 1 5 25 (residue_odd 15097993 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 15097993 5 [2, 2, 2, 3, 7, 13, 31, 223] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_31
    · exact prime_223
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5:ZMod 15097993)^7548996 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 15097993)^7548996 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 15097993)^7548996 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 15097993)^5032664 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (5:ZMod 15097993)^2156856 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (5:ZMod 15097993)^1161384 ≠ 1
      rw [hshort13]
      decide +kernel
    · change (5:ZMod 15097993)^487032 ≠ 1
      rw [hshort31]
      decide +kernel
    · change (5:ZMod 15097993)^67704 ≠ 1
      rw [hshort223]
      decide +kernel
#check prime_15097993

theorem prime_23631059 : Nat.Prime 23631059 := by
  have hmain : (2:ZMod 23631059)^23631058=1 := (residue_even 23631059 2 11815529 23631058 1 (residue_odd 23631059 2 5907764 3804690 23631058 (residue_even 23631059 2 2953882 3408356 3804690 (residue_even 23631059 2 1476941 14815546 3408356 (residue_odd 23631059 2 738470 18749786 14815546 (residue_even 23631059 2 369235 16786549 18749786 (residue_odd 23631059 2 184617 14244950 16786549 (residue_odd 23631059 2 92308 12518639 14244950 (residue_even 23631059 2 46154 2910314 12518639 (residue_even 23631059 2 23077 3327938 2910314 (residue_odd 23631059 2 11538 15055365 3327938 (residue_even 23631059 2 5769 11812505 15055365 (residue_odd 23631059 2 2884 8385874 11812505 (residue_even 23631059 2 1442 18988724 8385874 (residue_even 23631059 2 721 10114898 18988724 (residue_odd 23631059 2 360 18794618 10114898 (residue_even 23631059 2 180 4451138 18794618 (residue_even 23631059 2 90 15324994 4451138 (residue_even 23631059 2 45 17450555 15324994 (residue_odd 23631059 2 22 4194304 17450555 (residue_even 23631059 2 11 2048 4194304 (residue_odd 23631059 2 5 32 2048 (residue_odd 23631059 2 2 4 32 (residue_even 23631059 2 1 2 4 (residue_odd 23631059 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 23631059)^11815529=(23631058:ZMod 23631059) := (residue_odd 23631059 2 5907764 3804690 23631058 (residue_even 23631059 2 2953882 3408356 3804690 (residue_even 23631059 2 1476941 14815546 3408356 (residue_odd 23631059 2 738470 18749786 14815546 (residue_even 23631059 2 369235 16786549 18749786 (residue_odd 23631059 2 184617 14244950 16786549 (residue_odd 23631059 2 92308 12518639 14244950 (residue_even 23631059 2 46154 2910314 12518639 (residue_even 23631059 2 23077 3327938 2910314 (residue_odd 23631059 2 11538 15055365 3327938 (residue_even 23631059 2 5769 11812505 15055365 (residue_odd 23631059 2 2884 8385874 11812505 (residue_even 23631059 2 1442 18988724 8385874 (residue_even 23631059 2 721 10114898 18988724 (residue_odd 23631059 2 360 18794618 10114898 (residue_even 23631059 2 180 4451138 18794618 (residue_even 23631059 2 90 15324994 4451138 (residue_even 23631059 2 45 17450555 15324994 (residue_odd 23631059 2 22 4194304 17450555 (residue_even 23631059 2 11 2048 4194304 (residue_odd 23631059 2 5 32 2048 (residue_odd 23631059 2 2 4 32 (residue_even 23631059 2 1 2 4 (residue_odd 23631059 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort11 : (2:ZMod 23631059)^2148278=(2052633:ZMod 23631059) := (residue_even 23631059 2 1074139 17554949 2052633 (residue_odd 23631059 2 537069 9565357 17554949 (residue_odd 23631059 2 268534 13468841 9565357 (residue_even 23631059 2 134267 21882706 13468841 (residue_odd 23631059 2 67133 20684878 21882706 (residue_odd 23631059 2 33566 13728230 20684878 (residue_even 23631059 2 16783 4305442 13728230 (residue_odd 23631059 2 8391 19961078 4305442 (residue_odd 23631059 2 4195 5874047 19961078 (residue_odd 23631059 2 2097 294277 5874047 (residue_odd 23631059 2 1048 933454 294277 (residue_even 23631059 2 524 11858679 933454 (residue_even 23631059 2 262 9462075 11858679 (residue_even 23631059 2 131 7658161 9462075 (residue_odd 23631059 2 65 18875269 7658161 (residue_odd 23631059 2 32 17745617 18875269 (residue_even 23631059 2 16 65536 17745617 (residue_even 23631059 2 8 256 65536 (residue_even 23631059 2 4 16 256 (residue_even 23631059 2 2 4 16 (residue_even 23631059 2 1 2 4 (residue_odd 23631059 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort97649 : (2:ZMod 23631059)^242=(14948427:ZMod 23631059) := (residue_even 23631059 2 121 492100 14948427 (residue_odd 23631059 2 60 19051617 492100 (residue_even 23631059 2 30 10344169 19051617 (residue_even 23631059 2 15 32768 10344169 (residue_odd 23631059 2 7 128 32768 (residue_odd 23631059 2 3 8 128 (residue_odd 23631059 2 1 2 8 (residue_odd 23631059 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 23631059 2 [2, 11, 11, 97649] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_11
    · exact prime_97649
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2:ZMod 23631059)^11815529 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 23631059)^2148278 ≠ 1
      rw [hshort11]
      decide +kernel
    · change (2:ZMod 23631059)^2148278 ≠ 1
      rw [hshort11]
      decide +kernel
    · change (2:ZMod 23631059)^242 ≠ 1
      rw [hshort97649]
      decide +kernel
#check prime_23631059

theorem prime_30278527 : Nat.Prime 30278527 := by
  have hmain : (3:ZMod 30278527)^30278526=1 := (residue_even 30278527 3 15139263 30278526 1 (residue_odd 30278527 3 7569631 25824426 30278526 (residue_odd 30278527 3 3784815 1906998 25824426 (residue_odd 30278527 3 1892407 22072936 1906998 (residue_odd 30278527 3 946203 15836437 22072936 (residue_odd 30278527 3 473101 10430955 15836437 (residue_odd 30278527 3 236550 9428959 10430955 (residue_even 30278527 3 118275 19302567 9428959 (residue_odd 30278527 3 59137 29849882 19302567 (residue_odd 30278527 3 29568 6930890 29849882 (residue_even 30278527 3 14784 16081541 6930890 (residue_even 30278527 3 7392 6879545 16081541 (residue_even 30278527 3 3696 21545664 6879545 (residue_even 30278527 3 1848 23199881 21545664 (residue_even 30278527 3 924 25906137 23199881 (residue_even 30278527 3 462 17009041 25906137 (residue_even 30278527 3 231 5298927 17009041 (residue_odd 30278527 3 115 15251873 5298927 (residue_odd 30278527 3 57 26263095 15251873 (residue_odd 30278527 3 28 2772746 26263095 (residue_even 30278527 3 14 4782969 2772746 (residue_even 30278527 3 7 2187 4782969 (residue_odd 30278527 3 3 27 2187 (residue_odd 30278527 3 1 3 27 (residue_odd 30278527 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 30278527)^15139263=(30278526:ZMod 30278527) := (residue_odd 30278527 3 7569631 25824426 30278526 (residue_odd 30278527 3 3784815 1906998 25824426 (residue_odd 30278527 3 1892407 22072936 1906998 (residue_odd 30278527 3 946203 15836437 22072936 (residue_odd 30278527 3 473101 10430955 15836437 (residue_odd 30278527 3 236550 9428959 10430955 (residue_even 30278527 3 118275 19302567 9428959 (residue_odd 30278527 3 59137 29849882 19302567 (residue_odd 30278527 3 29568 6930890 29849882 (residue_even 30278527 3 14784 16081541 6930890 (residue_even 30278527 3 7392 6879545 16081541 (residue_even 30278527 3 3696 21545664 6879545 (residue_even 30278527 3 1848 23199881 21545664 (residue_even 30278527 3 924 25906137 23199881 (residue_even 30278527 3 462 17009041 25906137 (residue_even 30278527 3 231 5298927 17009041 (residue_odd 30278527 3 115 15251873 5298927 (residue_odd 30278527 3 57 26263095 15251873 (residue_odd 30278527 3 28 2772746 26263095 (residue_even 30278527 3 14 4782969 2772746 (residue_even 30278527 3 7 2187 4782969 (residue_odd 30278527 3 3 27 2187 (residue_odd 30278527 3 1 3 27 (residue_odd 30278527 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (3:ZMod 30278527)^10092842=(6681151:ZMod 30278527) := (residue_even 30278527 3 5046421 6681152 6681151 (residue_odd 30278527 3 2523210 28051476 6681152 (residue_even 30278527 3 1261605 8032843 28051476 (residue_odd 30278527 3 630802 7439220 8032843 (residue_even 30278527 3 315401 27277584 7439220 (residue_odd 30278527 3 157700 17212420 27277584 (residue_even 30278527 3 78850 13375991 17212420 (residue_even 30278527 3 39425 16642380 13375991 (residue_odd 30278527 3 19712 21071778 16642380 (residue_even 30278527 3 9856 24283494 21071778 (residue_even 30278527 3 4928 2535536 24283494 (residue_even 30278527 3 2464 13029711 2535536 (residue_even 30278527 3 1232 1354660 13029711 (residue_even 30278527 3 616 12539524 1354660 (residue_even 30278527 3 308 27783264 12539524 (residue_even 30278527 3 154 4939848 27783264 (residue_even 30278527 3 77 7753792 4939848 (residue_odd 30278527 3 38 11883065 7753792 (residue_even 30278527 3 19 11677441 11883065 (residue_odd 30278527 3 9 19683 11677441 (residue_odd 30278527 3 4 81 19683 (residue_even 30278527 3 2 9 81 (residue_even 30278527 3 1 3 9 (residue_odd 30278527 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort347 : (3:ZMod 30278527)^87258=(18911913:ZMod 30278527) := (residue_even 30278527 3 43629 26283900 18911913 (residue_odd 30278527 3 21814 15540464 26283900 (residue_even 30278527 3 10907 21527516 15540464 (residue_odd 30278527 3 5453 17016473 21527516 (residue_odd 30278527 3 2726 5612236 17016473 (residue_even 30278527 3 1363 14581247 5612236 (residue_odd 30278527 3 681 7505007 14581247 (residue_odd 30278527 3 340 1198253 7505007 (residue_even 30278527 3 170 10507555 1198253 (residue_even 30278527 3 85 4703952 10507555 (residue_odd 30278527 3 42 23893928 4703952 (residue_even 30278527 3 21 14261388 23893928 (residue_odd 30278527 3 10 59049 14261388 (residue_even 30278527 3 5 243 59049 (residue_odd 30278527 3 2 9 243 (residue_even 30278527 3 1 3 9 (residue_odd 30278527 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort14543 : (3:ZMod 30278527)^2082=(9609529:ZMod 30278527) := (residue_even 30278527 3 1041 29675213 9609529 (residue_odd 30278527 3 520 230890 29675213 (residue_even 30278527 3 260 12478592 230890 (residue_even 30278527 3 130 24788725 12478592 (residue_even 30278527 3 65 27347665 24788725 (residue_odd 30278527 3 32 12642737 27347665 (residue_even 30278527 3 16 12768194 12642737 (residue_even 30278527 3 8 6561 12768194 (residue_even 30278527 3 4 81 6561 (residue_even 30278527 3 2 9 81 (residue_even 30278527 3 1 3 9 (residue_odd 30278527 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 30278527 3 [2, 3, 347, 14543] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_347
    · exact prime_14543
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (3:ZMod 30278527)^15139263 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 30278527)^10092842 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (3:ZMod 30278527)^87258 ≠ 1
      rw [hshort347]
      decide +kernel
    · change (3:ZMod 30278527)^2082 ≠ 1
      rw [hshort14543]
      decide +kernel
#check prime_30278527

theorem prime_39594823 : Nat.Prime 39594823 := by
  have hmain : (5:ZMod 39594823)^39594822=1 := (residue_even 39594823 5 19797411 39594822 1 (residue_odd 39594823 5 9898705 31573479 39594822 (residue_odd 39594823 5 4949352 7250795 31573479 (residue_even 39594823 5 2474676 1475845 7250795 (residue_even 39594823 5 1237338 38542422 1475845 (residue_even 39594823 5 618669 26592837 38542422 (residue_odd 39594823 5 309334 9272370 26592837 (residue_even 39594823 5 154667 18366604 9272370 (residue_odd 39594823 5 77333 8771218 18366604 (residue_odd 39594823 5 38666 20880600 8771218 (residue_even 39594823 5 19333 21033140 20880600 (residue_odd 39594823 5 9666 20377814 21033140 (residue_even 39594823 5 4833 24920349 20377814 (residue_odd 39594823 5 2416 30852677 24920349 (residue_even 39594823 5 1208 9587232 30852677 (residue_even 39594823 5 604 30014659 9587232 (residue_even 39594823 5 302 23558763 30014659 (residue_even 39594823 5 151 10145882 23558763 (residue_odd 39594823 5 75 15206796 10145882 (residue_odd 39594823 5 37 13804207 15206796 (residue_odd 39594823 5 18 13233336 13804207 (residue_even 39594823 5 9 1953125 13233336 (residue_odd 39594823 5 4 625 1953125 (residue_even 39594823 5 2 25 625 (residue_even 39594823 5 1 5 25 (residue_odd 39594823 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (5:ZMod 39594823)^19797411=(39594822:ZMod 39594823) := (residue_odd 39594823 5 9898705 31573479 39594822 (residue_odd 39594823 5 4949352 7250795 31573479 (residue_even 39594823 5 2474676 1475845 7250795 (residue_even 39594823 5 1237338 38542422 1475845 (residue_even 39594823 5 618669 26592837 38542422 (residue_odd 39594823 5 309334 9272370 26592837 (residue_even 39594823 5 154667 18366604 9272370 (residue_odd 39594823 5 77333 8771218 18366604 (residue_odd 39594823 5 38666 20880600 8771218 (residue_even 39594823 5 19333 21033140 20880600 (residue_odd 39594823 5 9666 20377814 21033140 (residue_even 39594823 5 4833 24920349 20377814 (residue_odd 39594823 5 2416 30852677 24920349 (residue_even 39594823 5 1208 9587232 30852677 (residue_even 39594823 5 604 30014659 9587232 (residue_even 39594823 5 302 23558763 30014659 (residue_even 39594823 5 151 10145882 23558763 (residue_odd 39594823 5 75 15206796 10145882 (residue_odd 39594823 5 37 13804207 15206796 (residue_odd 39594823 5 18 13233336 13804207 (residue_even 39594823 5 9 1953125 13233336 (residue_odd 39594823 5 4 625 1953125 (residue_even 39594823 5 2 25 625 (residue_even 39594823 5 1 5 25 (residue_odd 39594823 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (5:ZMod 39594823)^13198274=(20831982:ZMod 39594823) := (residue_even 39594823 5 6599137 20831983 20831982 (residue_odd 39594823 5 3299568 6515005 20831983 (residue_even 39594823 5 1649784 30632362 6515005 (residue_even 39594823 5 824892 18156513 30632362 (residue_even 39594823 5 412446 18385586 18156513 (residue_even 39594823 5 206223 18296691 18385586 (residue_odd 39594823 5 103111 5266532 18296691 (residue_odd 39594823 5 51555 26857904 5266532 (residue_odd 39594823 5 25777 28584455 26857904 (residue_odd 39594823 5 12888 30610831 28584455 (residue_even 39594823 5 6444 468809 30610831 (residue_even 39594823 5 3222 22718235 468809 (residue_even 39594823 5 1611 10554178 22718235 (residue_odd 39594823 5 805 34640158 10554178 (residue_odd 39594823 5 402 13539602 34640158 (residue_even 39594823 5 201 21963530 13539602 (residue_odd 39594823 5 100 11174048 21963530 (residue_even 39594823 5 50 6361980 11174048 (residue_even 39594823 5 25 33546470 6361980 (residue_odd 39594823 5 12 6571687 33546470 (residue_even 39594823 5 6 15625 6571687 (residue_even 39594823 5 3 125 15625 (residue_odd 39594823 5 1 5 125 (residue_odd 39594823 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort19 : (5:ZMod 39594823)^2083938=(8043113:ZMod 39594823) := (residue_even 39594823 5 1041969 20348313 8043113 (residue_odd 39594823 5 520984 26143412 20348313 (residue_even 39594823 5 260492 29328960 26143412 (residue_even 39594823 5 130246 25193438 29328960 (residue_even 39594823 5 65123 11411316 25193438 (residue_odd 39594823 5 32561 25673061 11411316 (residue_odd 39594823 5 16280 32208797 25673061 (residue_even 39594823 5 8140 35275050 32208797 (residue_even 39594823 5 4070 28519341 35275050 (residue_even 39594823 5 2035 7898247 28519341 (residue_odd 39594823 5 1017 4056816 7898247 (residue_odd 39594823 5 508 24230272 4056816 (residue_even 39594823 5 254 28811765 24230272 (residue_even 39594823 5 127 8893368 28811765 (residue_odd 39594823 5 63 37169792 8893368 (residue_odd 39594823 5 31 7326876 37169792 (residue_odd 39594823 5 15 29564415 7326876 (residue_odd 39594823 5 7 78125 29564415 (residue_odd 39594823 5 3 125 78125 (residue_odd 39594823 5 1 5 125 (residue_odd 39594823 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort23 : (5:ZMod 39594823)^1721514=(13264385:ZMod 39594823) := (residue_even 39594823 5 860757 36195289 13264385 (residue_odd 39594823 5 430378 22424288 36195289 (residue_even 39594823 5 215189 30868244 22424288 (residue_odd 39594823 5 107594 14940974 30868244 (residue_even 39594823 5 53797 26849451 14940974 (residue_odd 39594823 5 26898 18786412 26849451 (residue_even 39594823 5 13449 30061941 18786412 (residue_odd 39594823 5 6724 15529983 30061941 (residue_even 39594823 5 3362 8800529 15529983 (residue_even 39594823 5 1681 2328928 8800529 (residue_odd 39594823 5 840 11282088 2328928 (residue_even 39594823 5 420 5480902 11282088 (residue_even 39594823 5 210 13155174 5480902 (residue_even 39594823 5 105 35860937 13155174 (residue_odd 39594823 5 52 670208 35860937 (residue_even 39594823 5 26 9353058 670208 (residue_even 39594823 5 13 32858435 9353058 (residue_odd 39594823 5 6 15625 32858435 (residue_even 39594823 5 3 125 15625 (residue_odd 39594823 5 1 5 125 (residue_odd 39594823 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort15101 : (5:ZMod 39594823)^2622=(12066057:ZMod 39594823) := (residue_even 39594823 5 1311 341437 12066057 (residue_odd 39594823 5 655 30464572 341437 (residue_odd 39594823 5 327 35619442 30464572 (residue_odd 39594823 5 163 17031376 35619442 (residue_odd 39594823 5 81 37249500 17031376 (residue_odd 39594823 5 40 22948486 37249500 (residue_even 39594823 5 20 14074816 22948486 (residue_even 39594823 5 10 9765625 14074816 (residue_even 39594823 5 5 3125 9765625 (residue_odd 39594823 5 2 25 3125 (residue_even 39594823 5 1 5 25 (residue_odd 39594823 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 39594823 5 [2, 3, 19, 23, 15101] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_23
    · exact prime_15101
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (5:ZMod 39594823)^19797411 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 39594823)^13198274 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (5:ZMod 39594823)^2083938 ≠ 1
      rw [hshort19]
      decide +kernel
    · change (5:ZMod 39594823)^1721514 ≠ 1
      rw [hshort23]
      decide +kernel
    · change (5:ZMod 39594823)^2622 ≠ 1
      rw [hshort15101]
      decide +kernel
#check prime_39594823

end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality
