import RequestProject.Parshin.AbsoluteBudgetCorestriction.Primes.Part04
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality

theorem prime_9431 : Nat.Prime 9431 := by norm_num

theorem prime_11863 : Nat.Prime 11863 := by
  have hmain : (3:ZMod 11863)^11862=1 := (residue_even 11863 3 5931 11862 1 (residue_odd 11863 3 2965 10059 11862 (residue_odd 11863 3 1482 2367 10059 (residue_even 11863 3 741 10182 2367 (residue_odd 11863 3 370 9077 10182 (residue_even 11863 3 185 7281 9077 (residue_odd 11863 3 92 11226 7281 (residue_even 11863 3 46 6427 11226 (residue_even 11863 3 23 469 6427 (residue_odd 11863 3 11 11065 469 (residue_odd 11863 3 5 243 11065 (residue_odd 11863 3 2 9 243 (residue_even 11863 3 1 3 9 (residue_odd 11863 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 11863)^5931=(11862:ZMod 11863) := (residue_odd 11863 3 2965 10059 11862 (residue_odd 11863 3 1482 2367 10059 (residue_even 11863 3 741 10182 2367 (residue_odd 11863 3 370 9077 10182 (residue_even 11863 3 185 7281 9077 (residue_odd 11863 3 92 11226 7281 (residue_even 11863 3 46 6427 11226 (residue_even 11863 3 23 469 6427 (residue_odd 11863 3 11 11065 469 (residue_odd 11863 3 5 243 11065 (residue_odd 11863 3 2 9 243 (residue_even 11863 3 1 3 9 (residue_odd 11863 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (3:ZMod 11863)^3954=(8637:ZMod 11863) := (residue_even 11863 3 1977 8638 8637 (residue_odd 11863 3 988 5029 8638 (residue_even 11863 3 494 1463 5029 (residue_even 11863 3 247 1726 1463 (residue_odd 11863 3 123 5057 1726 (residue_odd 11863 3 61 1971 5057 (residue_odd 11863 3 30 5485 1971 (residue_even 11863 3 15 6540 5485 (residue_odd 11863 3 7 2187 6540 (residue_odd 11863 3 3 27 2187 (residue_odd 11863 3 1 3 27 (residue_odd 11863 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort659 : (3:ZMod 11863)^18=(10498:ZMod 11863) := (residue_even 11863 3 9 7820 10498 (residue_odd 11863 3 4 81 7820 (residue_even 11863 3 2 9 81 (residue_even 11863 3 1 3 9 (residue_odd 11863 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 11863 3 [2, 3, 3, 659] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_659
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (3:ZMod 11863)^5931 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 11863)^3954 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (3:ZMod 11863)^3954 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (3:ZMod 11863)^18 ≠ 1
      rw [hshort659]
      decide +kernel
#check prime_11863

theorem prime_12343 : Nat.Prime 12343 := by
  have hmain : (7:ZMod 12343)^12342=1 := (residue_even 12343 7 6171 12342 1 (residue_odd 12343 7 3085 516 12342 (residue_odd 12343 7 1542 8712 516 (residue_even 12343 7 771 3888 8712 (residue_odd 12343 7 385 4866 3888 (residue_odd 12343 7 192 1887 4866 (residue_even 12343 7 96 4476 1887 (residue_even 12343 7 48 10523 4476 (residue_even 12343 7 24 9356 10523 (residue_even 12343 7 12 7460 9356 (residue_even 12343 7 6 6562 7460 (residue_even 12343 7 3 343 6562 (residue_odd 12343 7 1 7 343 (residue_odd 12343 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (7:ZMod 12343)^6171=(12342:ZMod 12343) := (residue_odd 12343 7 3085 516 12342 (residue_odd 12343 7 1542 8712 516 (residue_even 12343 7 771 3888 8712 (residue_odd 12343 7 385 4866 3888 (residue_odd 12343 7 192 1887 4866 (residue_even 12343 7 96 4476 1887 (residue_even 12343 7 48 10523 4476 (residue_even 12343 7 24 9356 10523 (residue_even 12343 7 12 7460 9356 (residue_even 12343 7 6 6562 7460 (residue_even 12343 7 3 343 6562 (residue_odd 12343 7 1 7 343 (residue_odd 12343 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (7:ZMod 12343)^4114=(3422:ZMod 12343) := (residue_even 12343 7 2057 3423 3422 (residue_odd 12343 7 1028 11640 3423 (residue_even 12343 7 514 2393 11640 (residue_even 12343 7 257 8765 2393 (residue_odd 12343 7 128 3814 8765 (residue_even 12343 7 64 5583 3814 (residue_even 12343 7 32 11853 5583 (residue_even 12343 7 16 1767 11853 (residue_even 12343 7 8 620 1767 (residue_even 12343 7 4 2401 620 (residue_even 12343 7 2 49 2401 (residue_even 12343 7 1 7 49 (residue_odd 12343 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort11 : (7:ZMod 12343)^1122=(10093:ZMod 12343) := (residue_even 12343 7 561 7313 10093 (residue_odd 12343 7 280 10358 7313 (residue_even 12343 7 140 1825 10358 (residue_even 12343 7 70 1622 1825 (residue_even 12343 7 35 4732 1622 (residue_odd 12343 7 17 26 4732 (residue_odd 12343 7 8 620 26 (residue_even 12343 7 4 2401 620 (residue_even 12343 7 2 49 2401 (residue_even 12343 7 1 7 49 (residue_odd 12343 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort17 : (7:ZMod 12343)^726=(3255:ZMod 12343) := (residue_even 12343 7 363 6883 3255 (residue_odd 12343 7 181 1519 6883 (residue_odd 12343 7 90 11343 1519 (residue_even 12343 7 45 11582 11343 (residue_odd 12343 7 22 4977 11582 (residue_even 12343 7 11 2829 4977 (residue_odd 12343 7 5 4464 2829 (residue_odd 12343 7 2 49 4464 (residue_even 12343 7 1 7 49 (residue_odd 12343 7 0 1 7 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 12343 7 [2, 3, 11, 11, 17] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_17
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (7:ZMod 12343)^6171 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (7:ZMod 12343)^4114 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (7:ZMod 12343)^1122 ≠ 1
      rw [hshort11]
      decide +kernel
    · change (7:ZMod 12343)^1122 ≠ 1
      rw [hshort11]
      decide +kernel
    · change (7:ZMod 12343)^726 ≠ 1
      rw [hshort17]
      decide +kernel
#check prime_12343

theorem prime_12511 : Nat.Prime 12511 := by
  have hmain : (3:ZMod 12511)^12510=1 := (residue_even 12511 3 6255 12510 1 (residue_odd 12511 3 3127 10248 12510 (residue_odd 12511 3 1563 11149 10248 (residue_odd 12511 3 781 1055 11149 (residue_odd 12511 3 390 728 1055 (residue_even 12511 3 195 9462 728 (residue_odd 12511 3 97 4151 9462 (residue_odd 12511 3 48 8288 4151 (residue_even 12511 3 24 4514 8288 (residue_even 12511 3 12 5979 4514 (residue_even 12511 3 6 729 5979 (residue_even 12511 3 3 27 729 (residue_odd 12511 3 1 3 27 (residue_odd 12511 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 12511)^6255=(12510:ZMod 12511) := (residue_odd 12511 3 3127 10248 12510 (residue_odd 12511 3 1563 11149 10248 (residue_odd 12511 3 781 1055 11149 (residue_odd 12511 3 390 728 1055 (residue_even 12511 3 195 9462 728 (residue_odd 12511 3 97 4151 9462 (residue_odd 12511 3 48 8288 4151 (residue_even 12511 3 24 4514 8288 (residue_even 12511 3 12 5979 4514 (residue_even 12511 3 6 729 5979 (residue_even 12511 3 3 27 729 (residue_odd 12511 3 1 3 27 (residue_odd 12511 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (3:ZMod 12511)^4170=(9116:ZMod 12511) := (residue_even 12511 3 2085 9117 9116 (residue_odd 12511 3 1042 11380 9117 (residue_even 12511 3 521 3718 11380 (residue_odd 12511 3 260 1565 3718 (residue_even 12511 3 130 11768 1565 (residue_even 12511 3 65 10545 11768 (residue_odd 12511 3 32 2817 10545 (residue_even 12511 3 16 8881 2817 (residue_even 12511 3 8 6561 8881 (residue_even 12511 3 4 81 6561 (residue_even 12511 3 2 9 81 (residue_even 12511 3 1 3 9 (residue_odd 12511 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (3:ZMod 12511)^2502=(7768:ZMod 12511) := (residue_even 12511 3 1251 10562 7768 (residue_odd 12511 3 625 8750 10562 (residue_odd 12511 3 312 4584 8750 (residue_even 12511 3 156 3925 4584 (residue_even 12511 3 78 4367 3925 (residue_even 12511 3 39 5367 4367 (residue_odd 12511 3 19 2078 5367 (residue_odd 12511 3 9 7172 2078 (residue_odd 12511 3 4 81 7172 (residue_even 12511 3 2 9 81 (residue_even 12511 3 1 3 9 (residue_odd 12511 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort139 : (3:ZMod 12511)^90=(12347:ZMod 12511) := (residue_even 12511 3 45 9111 12347 (residue_odd 12511 3 22 6062 9111 (residue_even 12511 3 11 1993 6062 (residue_odd 12511 3 5 243 1993 (residue_odd 12511 3 2 9 243 (residue_even 12511 3 1 3 9 (residue_odd 12511 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 12511 3 [2, 3, 3, 5, 139] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_139
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (3:ZMod 12511)^6255 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 12511)^4170 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (3:ZMod 12511)^4170 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (3:ZMod 12511)^2502 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (3:ZMod 12511)^90 ≠ 1
      rw [hshort139]
      decide +kernel
#check prime_12511

theorem prime_12641 : Nat.Prime 12641 := by
  have hmain : (3:ZMod 12641)^12640=1 := (residue_even 12641 3 6320 12640 1 (residue_even 12641 3 3160 12482 12640 (residue_even 12641 3 1580 2696 12482 (residue_even 12641 3 790 1831 2696 (residue_even 12641 3 395 340 1831 (residue_odd 12641 3 197 9900 340 (residue_odd 12641 3 98 748 9900 (residue_even 12641 3 49 8631 748 (residue_odd 12641 3 24 3900 8631 (residue_even 12641 3 12 519 3900 (residue_even 12641 3 6 729 519 (residue_even 12641 3 3 27 729 (residue_odd 12641 3 1 3 27 (residue_odd 12641 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 12641)^6320=(12640:ZMod 12641) := (residue_even 12641 3 3160 12482 12640 (residue_even 12641 3 1580 2696 12482 (residue_even 12641 3 790 1831 2696 (residue_even 12641 3 395 340 1831 (residue_odd 12641 3 197 9900 340 (residue_odd 12641 3 98 748 9900 (residue_even 12641 3 49 8631 748 (residue_odd 12641 3 24 3900 8631 (residue_even 12641 3 12 519 3900 (residue_even 12641 3 6 729 519 (residue_even 12641 3 3 27 729 (residue_odd 12641 3 1 3 27 (residue_odd 12641 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (3:ZMod 12641)^2528=(7540:ZMod 12641) := (residue_even 12641 3 1264 11657 7540 (residue_even 12641 3 632 5162 11657 (residue_even 12641 3 316 9144 5162 (residue_even 12641 3 158 3010 9144 (residue_even 12641 3 79 11054 3010 (residue_odd 12641 3 39 3657 11054 (residue_odd 12641 3 19 10004 3657 (residue_odd 12641 3 9 7042 10004 (residue_odd 12641 3 4 81 7042 (residue_even 12641 3 2 9 81 (residue_even 12641 3 1 3 9 (residue_odd 12641 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort79 : (3:ZMod 12641)^160=(1808:ZMod 12641) := (residue_even 12641 3 80 7880 1808 (residue_even 12641 3 40 10971 7880 (residue_even 12641 3 20 4730 10971 (residue_even 12641 3 10 8485 4730 (residue_even 12641 3 5 243 8485 (residue_odd 12641 3 2 9 243 (residue_even 12641 3 1 3 9 (residue_odd 12641 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 12641 3 [2, 2, 2, 2, 2, 5, 79] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_79
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3:ZMod 12641)^6320 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 12641)^6320 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 12641)^6320 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 12641)^6320 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 12641)^6320 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 12641)^2528 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (3:ZMod 12641)^160 ≠ 1
      rw [hshort79]
      decide +kernel
#check prime_12641

theorem prime_13337 : Nat.Prime 13337 := by
  have hmain : (3:ZMod 13337)^13336=1 := (residue_even 13337 3 6668 13336 1 (residue_even 13337 3 3334 12148 13336 (residue_even 13337 3 1667 4831 12148 (residue_odd 13337 3 833 8880 4831 (residue_odd 13337 3 416 11931 8880 (residue_even 13337 3 208 6078 11931 (residue_even 13337 3 104 11260 6078 (residue_even 13337 3 52 4146 11260 (residue_even 13337 3 26 7404 4146 (residue_even 13337 3 13 7220 7404 (residue_odd 13337 3 6 729 7220 (residue_even 13337 3 3 27 729 (residue_odd 13337 3 1 3 27 (residue_odd 13337 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 13337)^6668=(13336:ZMod 13337) := (residue_even 13337 3 3334 12148 13336 (residue_even 13337 3 1667 4831 12148 (residue_odd 13337 3 833 8880 4831 (residue_odd 13337 3 416 11931 8880 (residue_even 13337 3 208 6078 11931 (residue_even 13337 3 104 11260 6078 (residue_even 13337 3 52 4146 11260 (residue_even 13337 3 26 7404 4146 (residue_even 13337 3 13 7220 7404 (residue_odd 13337 3 6 729 7220 (residue_even 13337 3 3 27 729 (residue_odd 13337 3 1 3 27 (residue_odd 13337 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort1667 : (3:ZMod 13337)^8=(6561:ZMod 13337) := (residue_even 13337 3 4 81 6561 (residue_even 13337 3 2 9 81 (residue_even 13337 3 1 3 9 (residue_odd 13337 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 13337 3 [2, 2, 2, 1667] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1667
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (3:ZMod 13337)^6668 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 13337)^6668 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 13337)^6668 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 13337)^8 ≠ 1
      rw [hshort1667]
      decide +kernel
#check prime_13337

theorem prime_14543 : Nat.Prime 14543 := by
  have hmain : (5:ZMod 14543)^14542=1 := (residue_even 14543 5 7271 14542 1 (residue_odd 14543 5 3635 9385 14542 (residue_odd 14543 5 1817 2612 9385 (residue_odd 14543 5 908 7633 2612 (residue_even 14543 5 454 1027 7633 (residue_even 14543 5 227 12898 1027 (residue_odd 14543 5 113 5546 12898 (residue_odd 14543 5 56 11850 5546 (residue_even 14543 5 28 14034 11850 (residue_even 14543 5 14 7584 14034 (residue_even 14543 5 7 5410 7584 (residue_odd 14543 5 3 125 5410 (residue_odd 14543 5 1 5 125 (residue_odd 14543 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (5:ZMod 14543)^7271=(14542:ZMod 14543) := (residue_odd 14543 5 3635 9385 14542 (residue_odd 14543 5 1817 2612 9385 (residue_odd 14543 5 908 7633 2612 (residue_even 14543 5 454 1027 7633 (residue_even 14543 5 227 12898 1027 (residue_odd 14543 5 113 5546 12898 (residue_odd 14543 5 56 11850 5546 (residue_even 14543 5 28 14034 11850 (residue_even 14543 5 14 7584 14034 (residue_even 14543 5 7 5410 7584 (residue_odd 14543 5 3 125 5410 (residue_odd 14543 5 1 5 125 (residue_odd 14543 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort11 : (5:ZMod 14543)^1322=(6624:ZMod 14543) := (residue_even 14543 5 661 4835 6624 (residue_odd 14543 5 330 5125 4835 (residue_even 14543 5 165 1606 5125 (residue_odd 14543 5 82 5965 1606 (residue_even 14543 5 41 4545 5965 (residue_odd 14543 5 20 3636 4545 (residue_even 14543 5 10 7272 3636 (residue_even 14543 5 5 3125 7272 (residue_odd 14543 5 2 25 3125 (residue_even 14543 5 1 5 25 (residue_odd 14543 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort661 : (5:ZMod 14543)^22=(3642:ZMod 14543) := (residue_even 14543 5 11 7274 3642 (residue_odd 14543 5 5 3125 7274 (residue_odd 14543 5 2 25 3125 (residue_even 14543 5 1 5 25 (residue_odd 14543 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 14543 5 [2, 11, 661] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_661
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (5:ZMod 14543)^7271 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 14543)^1322 ≠ 1
      rw [hshort11]
      decide +kernel
    · change (5:ZMod 14543)^22 ≠ 1
      rw [hshort661]
      decide +kernel
#check prime_14543

theorem prime_15101 : Nat.Prime 15101 := by
  have hmain : (2:ZMod 15101)^15100=1 := (residue_even 15101 2 7550 15100 1 (residue_even 15101 2 3775 1943 15100 (residue_odd 15101 2 1887 972 1943 (residue_odd 15101 2 943 13108 972 (residue_odd 15101 2 471 5207 13108 (residue_odd 15101 2 235 12122 5207 (residue_odd 15101 2 117 13604 12122 (residue_odd 15101 2 58 10499 13604 (residue_even 15101 2 29 160 10499 (residue_odd 15101 2 14 1283 160 (residue_even 15101 2 7 128 1283 (residue_odd 15101 2 3 8 128 (residue_odd 15101 2 1 2 8 (residue_odd 15101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 15101)^7550=(15100:ZMod 15101) := (residue_even 15101 2 3775 1943 15100 (residue_odd 15101 2 1887 972 1943 (residue_odd 15101 2 943 13108 972 (residue_odd 15101 2 471 5207 13108 (residue_odd 15101 2 235 12122 5207 (residue_odd 15101 2 117 13604 12122 (residue_odd 15101 2 58 10499 13604 (residue_even 15101 2 29 160 10499 (residue_odd 15101 2 14 1283 160 (residue_even 15101 2 7 128 1283 (residue_odd 15101 2 3 8 128 (residue_odd 15101 2 1 2 8 (residue_odd 15101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (2:ZMod 15101)^3020=(5826:ZMod 15101) := (residue_even 15101 2 1510 731 5826 (residue_even 15101 2 755 4710 731 (residue_odd 15101 2 377 2377 4710 (residue_odd 15101 2 188 4594 2377 (residue_even 15101 2 94 11482 4594 (residue_even 15101 2 47 7563 11482 (residue_odd 15101 2 23 7553 7563 (residue_odd 15101 2 11 2048 7553 (residue_odd 15101 2 5 32 2048 (residue_odd 15101 2 2 4 32 (residue_even 15101 2 1 2 4 (residue_odd 15101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort151 : (2:ZMod 15101)^100=(10000:ZMod 15101) := (residue_even 15101 2 50 100 10000 (residue_even 15101 2 25 10 100 (residue_odd 15101 2 12 4096 10 (residue_even 15101 2 6 64 4096 (residue_even 15101 2 3 8 64 (residue_odd 15101 2 1 2 8 (residue_odd 15101 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 15101 2 [2, 2, 5, 5, 151] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_151
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2:ZMod 15101)^7550 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 15101)^7550 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 15101)^3020 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (2:ZMod 15101)^3020 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (2:ZMod 15101)^100 ≠ 1
      rw [hshort151]
      decide +kernel
#check prime_15101

theorem prime_15809 : Nat.Prime 15809 := by
  have hmain : (3:ZMod 15809)^15808=1 := (residue_even 15809 3 7904 15808 1 (residue_even 15809 3 3952 6520 15808 (residue_even 15809 3 1976 13670 6520 (residue_even 15809 3 988 7300 13670 (residue_even 15809 3 494 3825 7300 (residue_even 15809 3 247 12911 3825 (residue_odd 15809 3 123 6448 12911 (residue_odd 15809 3 61 6075 6448 (residue_odd 15809 3 30 15764 6075 (residue_even 15809 3 15 10144 15764 (residue_odd 15809 3 7 2187 10144 (residue_odd 15809 3 3 27 2187 (residue_odd 15809 3 1 3 27 (residue_odd 15809 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 15809)^7904=(15808:ZMod 15809) := (residue_even 15809 3 3952 6520 15808 (residue_even 15809 3 1976 13670 6520 (residue_even 15809 3 988 7300 13670 (residue_even 15809 3 494 3825 7300 (residue_even 15809 3 247 12911 3825 (residue_odd 15809 3 123 6448 12911 (residue_odd 15809 3 61 6075 6448 (residue_odd 15809 3 30 15764 6075 (residue_even 15809 3 15 10144 15764 (residue_odd 15809 3 7 2187 10144 (residue_odd 15809 3 3 27 2187 (residue_odd 15809 3 1 3 27 (residue_odd 15809 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort13 : (3:ZMod 15809)^1216=(5877:ZMod 15809) := (residue_even 15809 3 608 15385 5877 (residue_even 15809 3 304 3976 15385 (residue_even 15809 3 152 13943 3976 (residue_even 15809 3 76 1318 13943 (residue_even 15809 3 38 5126 1318 (residue_even 15809 3 19 15405 5126 (residue_odd 15809 3 9 3874 15405 (residue_odd 15809 3 4 81 3874 (residue_even 15809 3 2 9 81 (residue_even 15809 3 1 3 9 (residue_odd 15809 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort19 : (3:ZMod 15809)^832=(5893:ZMod 15809) := (residue_even 15809 3 416 2987 5893 (residue_even 15809 3 208 777 2987 (residue_even 15809 3 104 9219 777 (residue_even 15809 3 52 781 9219 (residue_even 15809 3 26 1756 781 (residue_even 15809 3 13 13423 1756 (residue_odd 15809 3 6 729 13423 (residue_even 15809 3 3 27 729 (residue_odd 15809 3 1 3 27 (residue_odd 15809 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 15809 3 [2, 2, 2, 2, 2, 2, 13, 19] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_19
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3:ZMod 15809)^7904 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 15809)^7904 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 15809)^7904 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 15809)^7904 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 15809)^7904 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 15809)^7904 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 15809)^1216 ≠ 1
      rw [hshort13]
      decide +kernel
    · change (3:ZMod 15809)^832 ≠ 1
      rw [hshort19]
      decide +kernel
#check prime_15809

theorem prime_17333 : Nat.Prime 17333 := by
  have hmain : (2:ZMod 17333)^17332=1 := (residue_even 17333 2 8666 17332 1 (residue_even 17333 2 4333 8245 17332 (residue_odd 17333 2 2166 13210 8245 (residue_even 17333 2 1083 8652 13210 (residue_odd 17333 2 541 14955 8652 (residue_odd 17333 2 270 9126 14955 (residue_even 17333 2 135 5159 9126 (residue_odd 17333 2 67 6268 5159 (residue_odd 17333 2 33 11786 6268 (residue_odd 17333 2 16 13537 11786 (residue_even 17333 2 8 256 13537 (residue_even 17333 2 4 16 256 (residue_even 17333 2 2 4 16 (residue_even 17333 2 1 2 4 (residue_odd 17333 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 17333)^8666=(17332:ZMod 17333) := (residue_even 17333 2 4333 8245 17332 (residue_odd 17333 2 2166 13210 8245 (residue_even 17333 2 1083 8652 13210 (residue_odd 17333 2 541 14955 8652 (residue_odd 17333 2 270 9126 14955 (residue_even 17333 2 135 5159 9126 (residue_odd 17333 2 67 6268 5159 (residue_odd 17333 2 33 11786 6268 (residue_odd 17333 2 16 13537 11786 (residue_even 17333 2 8 256 13537 (residue_even 17333 2 4 16 256 (residue_even 17333 2 2 4 16 (residue_even 17333 2 1 2 4 (residue_odd 17333 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7 : (2:ZMod 17333)^2476=(10507:ZMod 17333) := (residue_even 17333 2 1238 8889 10507 (residue_even 17333 2 619 2357 8889 (residue_odd 17333 2 309 12020 2357 (residue_odd 17333 2 154 4475 12020 (residue_even 17333 2 77 5222 4475 (residue_odd 17333 2 38 13159 5222 (residue_even 17333 2 19 4298 13159 (residue_odd 17333 2 9 512 4298 (residue_odd 17333 2 4 16 512 (residue_even 17333 2 2 4 16 (residue_even 17333 2 1 2 4 (residue_odd 17333 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort619 : (2:ZMod 17333)^28=(16618:ZMod 17333) := (residue_even 17333 2 14 16384 16618 (residue_even 17333 2 7 128 16384 (residue_odd 17333 2 3 8 128 (residue_odd 17333 2 1 2 8 (residue_odd 17333 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 17333 2 [2, 2, 7, 619] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_619
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2:ZMod 17333)^8666 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 17333)^8666 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 17333)^2476 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (2:ZMod 17333)^28 ≠ 1
      rw [hshort619]
      decide +kernel
#check prime_17333

theorem prime_17837 : Nat.Prime 17837 := by
  have hmain : (2:ZMod 17837)^17836=1 := (residue_even 17837 2 8918 17836 1 (residue_even 17837 2 4459 17156 17836 (residue_odd 17837 2 2229 17497 17156 (residue_odd 17837 2 1114 7944 17497 (residue_even 17837 2 557 12354 7944 (residue_odd 17837 2 278 7226 12354 (residue_even 17837 2 139 8297 7226 (residue_odd 17837 2 69 16924 8297 (residue_odd 17837 2 34 2101 16924 (residue_even 17837 2 17 6213 2101 (residue_odd 17837 2 8 256 6213 (residue_even 17837 2 4 16 256 (residue_even 17837 2 2 4 16 (residue_even 17837 2 1 2 4 (residue_odd 17837 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 17837)^8918=(17836:ZMod 17837) := (residue_even 17837 2 4459 17156 17836 (residue_odd 17837 2 2229 17497 17156 (residue_odd 17837 2 1114 7944 17497 (residue_even 17837 2 557 12354 7944 (residue_odd 17837 2 278 7226 12354 (residue_even 17837 2 139 8297 7226 (residue_odd 17837 2 69 16924 8297 (residue_odd 17837 2 34 2101 16924 (residue_even 17837 2 17 6213 2101 (residue_odd 17837 2 8 256 6213 (residue_even 17837 2 4 16 256 (residue_even 17837 2 2 4 16 (residue_even 17837 2 1 2 4 (residue_odd 17837 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort7 : (2:ZMod 17837)^2548=(2935:ZMod 17837) := (residue_even 17837 2 1274 11778 2935 (residue_even 17837 2 637 1154 11778 (residue_odd 17837 2 318 1963 1154 (residue_even 17837 2 159 2648 1963 (residue_odd 17837 2 79 10449 2648 (residue_odd 17837 2 39 13721 10449 (residue_odd 17837 2 19 7015 13721 (residue_odd 17837 2 9 512 7015 (residue_odd 17837 2 4 16 512 (residue_even 17837 2 2 4 16 (residue_even 17837 2 1 2 4 (residue_odd 17837 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort13 : (2:ZMod 17837)^1372=(11895:ZMod 17837) := (residue_even 17837 2 686 3772 11895 (residue_even 17837 2 343 147 3772 (residue_odd 17837 2 171 1312 147 (residue_odd 17837 2 85 8767 1312 (residue_odd 17837 2 42 2746 8767 (residue_even 17837 2 21 10223 2746 (residue_odd 17837 2 10 1024 10223 (residue_even 17837 2 5 32 1024 (residue_odd 17837 2 2 4 32 (residue_even 17837 2 1 2 4 (residue_odd 17837 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 17837 2 [2, 2, 7, 7, 7, 13] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_13
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2:ZMod 17837)^8918 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 17837)^8918 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 17837)^2548 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (2:ZMod 17837)^2548 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (2:ZMod 17837)^2548 ≠ 1
      rw [hshort7]
      decide +kernel
    · change (2:ZMod 17837)^1372 ≠ 1
      rw [hshort13]
      decide +kernel
#check prime_17837

theorem prime_19301 : Nat.Prime 19301 := by
  have hmain : (2:ZMod 19301)^19300=1 := (residue_even 19301 2 9650 19300 1 (residue_even 19301 2 4825 10244 19300 (residue_odd 19301 2 2412 4528 10244 (residue_even 19301 2 1206 10722 4528 (residue_even 19301 2 603 1538 10722 (residue_odd 19301 2 301 3066 1538 (residue_odd 19301 2 150 6124 3066 (residue_even 19301 2 75 3123 6124 (residue_odd 19301 2 37 6652 3123 (residue_odd 19301 2 18 11231 6652 (residue_even 19301 2 9 512 11231 (residue_odd 19301 2 4 16 512 (residue_even 19301 2 2 4 16 (residue_even 19301 2 1 2 4 (residue_odd 19301 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 19301)^9650=(19300:ZMod 19301) := (residue_even 19301 2 4825 10244 19300 (residue_odd 19301 2 2412 4528 10244 (residue_even 19301 2 1206 10722 4528 (residue_even 19301 2 603 1538 10722 (residue_odd 19301 2 301 3066 1538 (residue_odd 19301 2 150 6124 3066 (residue_even 19301 2 75 3123 6124 (residue_odd 19301 2 37 6652 3123 (residue_odd 19301 2 18 11231 6652 (residue_even 19301 2 9 512 11231 (residue_odd 19301 2 4 16 512 (residue_even 19301 2 2 4 16 (residue_even 19301 2 1 2 4 (residue_odd 19301 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort5 : (2:ZMod 19301)^3860=(5922:ZMod 19301) := (residue_even 19301 2 1930 14678 5922 (residue_even 19301 2 965 1514 14678 (residue_odd 19301 2 482 15864 1514 (residue_even 19301 2 241 12220 15864 (residue_odd 19301 2 120 15937 12220 (residue_even 19301 2 60 15122 15937 (residue_even 19301 2 30 7893 15122 (residue_even 19301 2 15 13467 7893 (residue_odd 19301 2 7 128 13467 (residue_odd 19301 2 3 8 128 (residue_odd 19301 2 1 2 8 (residue_odd 19301 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort193 : (2:ZMod 19301)^100=(15759:ZMod 19301) := (residue_even 19301 2 50 6461 15759 (residue_even 19301 2 25 9294 6461 (residue_odd 19301 2 12 4096 9294 (residue_even 19301 2 6 64 4096 (residue_even 19301 2 3 8 64 (residue_odd 19301 2 1 2 8 (residue_odd 19301 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 19301 2 [2, 2, 5, 5, 193] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_193
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2:ZMod 19301)^9650 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 19301)^9650 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 19301)^3860 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (2:ZMod 19301)^3860 ≠ 1
      rw [hshort5]
      decide +kernel
    · change (2:ZMod 19301)^100 ≠ 1
      rw [hshort193]
      decide +kernel
#check prime_19301

theorem prime_20177 : Nat.Prime 20177 := by
  have hmain : (3:ZMod 20177)^20176=1 := (residue_even 20177 3 10088 20176 1 (residue_even 20177 3 5044 10830 20176 (residue_even 20177 3 2522 15088 10830 (residue_even 20177 3 1261 6431 15088 (residue_odd 20177 3 630 10067 6431 (residue_even 20177 3 315 14316 10067 (residue_odd 20177 3 157 2898 14316 (residue_odd 20177 3 78 8129 2898 (residue_even 20177 3 39 19381 8129 (residue_odd 20177 3 19 5736 19381 (residue_odd 20177 3 9 19683 5736 (residue_odd 20177 3 4 81 19683 (residue_even 20177 3 2 9 81 (residue_even 20177 3 1 3 9 (residue_odd 20177 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (3:ZMod 20177)^10088=(20176:ZMod 20177) := (residue_even 20177 3 5044 10830 20176 (residue_even 20177 3 2522 15088 10830 (residue_even 20177 3 1261 6431 15088 (residue_odd 20177 3 630 10067 6431 (residue_even 20177 3 315 14316 10067 (residue_odd 20177 3 157 2898 14316 (residue_odd 20177 3 78 8129 2898 (residue_even 20177 3 39 19381 8129 (residue_odd 20177 3 19 5736 19381 (residue_odd 20177 3 9 19683 5736 (residue_odd 20177 3 4 81 19683 (residue_even 20177 3 2 9 81 (residue_even 20177 3 1 3 9 (residue_odd 20177 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort13 : (3:ZMod 20177)^1552=(19991:ZMod 20177) := (residue_even 20177 3 776 1852 19991 (residue_even 20177 3 388 13592 1852 (residue_even 20177 3 194 5989 13592 (residue_even 20177 3 97 19074 5989 (residue_odd 20177 3 48 9861 19074 (residue_even 20177 3 24 1635 9861 (residue_even 20177 3 12 6839 1635 (residue_even 20177 3 6 729 6839 (residue_even 20177 3 3 27 729 (residue_odd 20177 3 1 3 27 (residue_odd 20177 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort97 : (3:ZMod 20177)^208=(15326:ZMod 20177) := (residue_even 20177 3 104 8979 15326 (residue_even 20177 3 52 11838 8979 (residue_even 20177 3 26 14715 11838 (residue_even 20177 3 13 340 14715 (residue_odd 20177 3 6 729 340 (residue_even 20177 3 3 27 729 (residue_odd 20177 3 1 3 27 (residue_odd 20177 3 0 1 3 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 20177 3 [2, 2, 2, 2, 13, 97] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_97
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3:ZMod 20177)^10088 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 20177)^10088 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 20177)^10088 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 20177)^10088 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (3:ZMod 20177)^1552 ≠ 1
      rw [hshort13]
      decide +kernel
    · change (3:ZMod 20177)^208 ≠ 1
      rw [hshort97]
      decide +kernel
#check prime_20177

theorem prime_22273 : Nat.Prime 22273 := by
  have hmain : (5:ZMod 22273)^22272=1 := (residue_even 22273 5 11136 22272 1 (residue_even 22273 5 5568 8867 22272 (residue_even 22273 5 2784 4991 8867 (residue_even 22273 5 1392 18675 4991 (residue_even 22273 5 696 16936 18675 (residue_even 22273 5 348 16377 16936 (residue_even 22273 5 174 3810 16377 (residue_even 22273 5 87 12175 3810 (residue_odd 22273 5 43 12466 12175 (residue_odd 22273 5 21 5911 12466 (residue_odd 22273 5 10 10051 5911 (residue_even 22273 5 5 3125 10051 (residue_odd 22273 5 2 25 3125 (residue_even 22273 5 1 5 25 (residue_odd 22273 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (5:ZMod 22273)^11136=(22272:ZMod 22273) := (residue_even 22273 5 5568 8867 22272 (residue_even 22273 5 2784 4991 8867 (residue_even 22273 5 1392 18675 4991 (residue_even 22273 5 696 16936 18675 (residue_even 22273 5 348 16377 16936 (residue_even 22273 5 174 3810 16377 (residue_even 22273 5 87 12175 3810 (residue_odd 22273 5 43 12466 12175 (residue_odd 22273 5 21 5911 12466 (residue_odd 22273 5 10 10051 5911 (residue_even 22273 5 5 3125 10051 (residue_odd 22273 5 2 25 3125 (residue_even 22273 5 1 5 25 (residue_odd 22273 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort3 : (5:ZMod 22273)^7424=(9638:ZMod 22273) := (residue_even 22273 5 3712 9639 9638 (residue_even 22273 5 1856 1355 9639 (residue_even 22273 5 928 15340 1355 (residue_even 22273 5 464 13018 15340 (residue_even 22273 5 232 16440 13018 (residue_even 22273 5 116 19498 16440 (residue_even 22273 5 58 18419 19498 (residue_even 22273 5 29 9284 18419 (residue_odd 22273 5 14 889 9284 (residue_even 22273 5 7 11306 889 (residue_odd 22273 5 3 125 11306 (residue_odd 22273 5 1 5 125 (residue_odd 22273 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort29 : (5:ZMod 22273)^768=(18428:ZMod 22273) := (residue_even 22273 5 384 4870 18428 (residue_even 22273 5 192 16238 4870 (residue_even 22273 5 96 18431 16238 (residue_even 22273 5 48 773 18431 (residue_even 22273 5 24 3866 773 (residue_even 22273 5 12 6272 3866 (residue_even 22273 5 6 15625 6272 (residue_even 22273 5 3 125 15625 (residue_odd 22273 5 1 5 125 (residue_odd 22273 5 0 1 5 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 22273 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 29] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5:ZMod 22273)^11136 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 22273)^11136 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 22273)^11136 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 22273)^11136 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 22273)^11136 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 22273)^11136 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 22273)^11136 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 22273)^11136 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (5:ZMod 22273)^7424 ≠ 1
      rw [hshort3]
      decide +kernel
    · change (5:ZMod 22273)^768 ≠ 1
      rw [hshort29]
      decide +kernel
#check prime_22273

theorem prime_25373 : Nat.Prime 25373 := by
  have hmain : (2:ZMod 25373)^25372=1 := (residue_even 25373 2 12686 25372 1 (residue_even 25373 2 6343 16126 25372 (residue_odd 25373 2 3171 20750 16126 (residue_odd 25373 2 1585 9888 20750 (residue_odd 25373 2 792 13490 9888 (residue_even 25373 2 396 24064 13490 (residue_even 25373 2 198 9872 24064 (residue_even 25373 2 99 20679 9872 (residue_odd 25373 2 49 21567 20679 (residue_odd 25373 2 24 5663 21567 (residue_even 25373 2 12 4096 5663 (residue_even 25373 2 6 64 4096 (residue_even 25373 2 3 8 64 (residue_odd 25373 2 1 2 8 (residue_odd 25373 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort2 : (2:ZMod 25373)^12686=(25372:ZMod 25373) := (residue_even 25373 2 6343 16126 25372 (residue_odd 25373 2 3171 20750 16126 (residue_odd 25373 2 1585 9888 20750 (residue_odd 25373 2 792 13490 9888 (residue_even 25373 2 396 24064 13490 (residue_even 25373 2 198 9872 24064 (residue_even 25373 2 99 20679 9872 (residue_odd 25373 2 49 21567 20679 (residue_odd 25373 2 24 5663 21567 (residue_even 25373 2 12 4096 5663 (residue_even 25373 2 6 64 4096 (residue_even 25373 2 3 8 64 (residue_odd 25373 2 1 2 8 (residue_odd 25373 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  have hshort6343 : (2:ZMod 25373)^4=(16:ZMod 25373) := (residue_even 25373 2 2 4 16 (residue_even 25373 2 1 2 4 (residue_odd 25373 2 0 1 2 (by simp) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
  apply lucas_residue_certificate 25373 2 [2, 2, 6343] (by decide +kernel) ?_ hmain ?_
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_6343
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2:ZMod 25373)^12686 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 25373)^12686 ≠ 1
      rw [hshort2]
      decide +kernel
    · change (2:ZMod 25373)^4 ≠ 1
      rw [hshort6343]
      decide +kernel
#check prime_25373

end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality
