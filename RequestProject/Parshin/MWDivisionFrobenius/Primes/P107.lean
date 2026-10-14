import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P107
open Finite
local instance : Fact (Nat.Prime 107) := ⟨by decide +kernel⟩
abbrev F := ZMod 107
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_1_44 : Point := lift (some (1,44)) smooth (by decide +kernel)
def point_1_63 : Point := lift (some (1,63)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_97 : Point := lift (some (4,97)) smooth (by decide +kernel)
def point_6_22 : Point := lift (some (6,22)) smooth (by decide +kernel)
def point_6_85 : Point := lift (some (6,85)) smooth (by decide +kernel)
def point_7_37 : Point := lift (some (7,37)) smooth (by decide +kernel)
def point_8_7 : Point := lift (some (8,7)) smooth (by decide +kernel)
def point_8_100 : Point := lift (some (8,100)) smooth (by decide +kernel)
def point_9_32 : Point := lift (some (9,32)) smooth (by decide +kernel)
def point_11_50 : Point := lift (some (11,50)) smooth (by decide +kernel)
def point_11_57 : Point := lift (some (11,57)) smooth (by decide +kernel)
def point_15_34 : Point := lift (some (15,34)) smooth (by decide +kernel)
def point_17_12 : Point := lift (some (17,12)) smooth (by decide +kernel)
def point_17_95 : Point := lift (some (17,95)) smooth (by decide +kernel)
def point_19_17 : Point := lift (some (19,17)) smooth (by decide +kernel)
def point_19_90 : Point := lift (some (19,90)) smooth (by decide +kernel)
def point_20_35 : Point := lift (some (20,35)) smooth (by decide +kernel)
def point_21_26 : Point := lift (some (21,26)) smooth (by decide +kernel)
def point_21_81 : Point := lift (some (21,81)) smooth (by decide +kernel)
def point_22_50 : Point := lift (some (22,50)) smooth (by decide +kernel)
def point_22_57 : Point := lift (some (22,57)) smooth (by decide +kernel)
def point_23_47 : Point := lift (some (23,47)) smooth (by decide +kernel)
def point_23_60 : Point := lift (some (23,60)) smooth (by decide +kernel)
def point_24_39 : Point := lift (some (24,39)) smooth (by decide +kernel)
def point_24_68 : Point := lift (some (24,68)) smooth (by decide +kernel)
def point_25_11 : Point := lift (some (25,11)) smooth (by decide +kernel)
def point_25_96 : Point := lift (some (25,96)) smooth (by decide +kernel)
def point_26_35 : Point := lift (some (26,35)) smooth (by decide +kernel)
def point_26_72 : Point := lift (some (26,72)) smooth (by decide +kernel)
def point_29_19 : Point := lift (some (29,19)) smooth (by decide +kernel)
def point_29_88 : Point := lift (some (29,88)) smooth (by decide +kernel)
def point_30_29 : Point := lift (some (30,29)) smooth (by decide +kernel)
def point_31_18 : Point := lift (some (31,18)) smooth (by decide +kernel)
def point_31_89 : Point := lift (some (31,89)) smooth (by decide +kernel)
def point_32_10 : Point := lift (some (32,10)) smooth (by decide +kernel)
def point_32_97 : Point := lift (some (32,97)) smooth (by decide +kernel)
def point_35_47 : Point := lift (some (35,47)) smooth (by decide +kernel)
def point_35_60 : Point := lift (some (35,60)) smooth (by decide +kernel)
def point_40_69 : Point := lift (some (40,69)) smooth (by decide +kernel)
def point_41_32 : Point := lift (some (41,32)) smooth (by decide +kernel)
def point_42_84 : Point := lift (some (42,84)) smooth (by decide +kernel)
def point_44_80 : Point := lift (some (44,80)) smooth (by decide +kernel)
def point_49_60 : Point := lift (some (49,60)) smooth (by decide +kernel)
def point_53_14 : Point := lift (some (53,14)) smooth (by decide +kernel)
def point_53_93 : Point := lift (some (53,93)) smooth (by decide +kernel)
def point_55_48 : Point := lift (some (55,48)) smooth (by decide +kernel)
def point_55_59 : Point := lift (some (55,59)) smooth (by decide +kernel)
def point_56_31 : Point := lift (some (56,31)) smooth (by decide +kernel)
def point_57_32 : Point := lift (some (57,32)) smooth (by decide +kernel)
def point_57_75 : Point := lift (some (57,75)) smooth (by decide +kernel)
def point_59_16 : Point := lift (some (59,16)) smooth (by decide +kernel)
def point_59_91 : Point := lift (some (59,91)) smooth (by decide +kernel)
def point_60_87 : Point := lift (some (60,87)) smooth (by decide +kernel)
def point_61_35 : Point := lift (some (61,35)) smooth (by decide +kernel)
def point_61_72 : Point := lift (some (61,72)) smooth (by decide +kernel)
def point_62_13 : Point := lift (some (62,13)) smooth (by decide +kernel)
def point_62_94 : Point := lift (some (62,94)) smooth (by decide +kernel)
def point_64_28 : Point := lift (some (64,28)) smooth (by decide +kernel)
def point_64_79 : Point := lift (some (64,79)) smooth (by decide +kernel)
def point_68_6 : Point := lift (some (68,6)) smooth (by decide +kernel)
def point_68_101 : Point := lift (some (68,101)) smooth (by decide +kernel)
def point_69_76 : Point := lift (some (69,76)) smooth (by decide +kernel)
def point_70_38 : Point := lift (some (70,38)) smooth (by decide +kernel)
def point_70_69 : Point := lift (some (70,69)) smooth (by decide +kernel)
def point_71_10 : Point := lift (some (71,10)) smooth (by decide +kernel)
def point_71_97 : Point := lift (some (71,97)) smooth (by decide +kernel)
def point_73_27 : Point := lift (some (73,27)) smooth (by decide +kernel)
def point_73_80 : Point := lift (some (73,80)) smooth (by decide +kernel)
def point_74_50 : Point := lift (some (74,50)) smooth (by decide +kernel)
def point_79_42 : Point := lift (some (79,42)) smooth (by decide +kernel)
def point_79_65 : Point := lift (some (79,65)) smooth (by decide +kernel)
def point_80_46 : Point := lift (some (80,46)) smooth (by decide +kernel)
def point_80_61 : Point := lift (some (80,61)) smooth (by decide +kernel)
def point_89_31 : Point := lift (some (89,31)) smooth (by decide +kernel)
def point_89_76 : Point := lift (some (89,76)) smooth (by decide +kernel)
def point_91_19 : Point := lift (some (91,19)) smooth (by decide +kernel)
def point_93_74 : Point := lift (some (93,74)) smooth (by decide +kernel)
def point_94_19 : Point := lift (some (94,19)) smooth (by decide +kernel)
def point_94_88 : Point := lift (some (94,88)) smooth (by decide +kernel)
def point_95_25 : Point := lift (some (95,25)) smooth (by decide +kernel)
def point_95_82 : Point := lift (some (95,82)) smooth (by decide +kernel)
def point_97_27 : Point := lift (some (97,27)) smooth (by decide +kernel)
def point_97_80 : Point := lift (some (97,80)) smooth (by decide +kernel)
def point_102_30 : Point := lift (some (102,30)) smooth (by decide +kernel)
def point_102_77 : Point := lift (some (102,77)) smooth (by decide +kernel)
def point_104_38 : Point := lift (some (104,38)) smooth (by decide +kernel)
def point_104_69 : Point := lift (some (104,69)) smooth (by decide +kernel)
def point_105_9 : Point := lift (some (105,9)) smooth (by decide +kernel)
def point_105_98 : Point := lift (some (105,98)) smooth (by decide +kernel)
def T : Point := point_4_97
theorem coords_T : coords T=some (4,97) := by decide +kernel
namespace Row9
def sourcePairs : List (ℕ × ℕ) := [(2,10),(2,97),(3,23),(3,40),(3,67),(3,84),(5,11),(5,50),(5,57),(5,96),(14,43),(14,64),(16,47),(16,60),(18,10),(18,35),(18,72),(18,97),(19,6),(19,12),(19,95),(19,101),(23,11),(23,96),(25,13),(25,94),(28,27),(28,80),(29,14),(29,25),(29,82),(29,93),(32,37),(32,46),(32,61),(32,70),(34,29),(34,51),(34,56),(34,78),(37,43),(37,64),(38,51),(38,56),(39,25),(39,82),(41,50),(41,57),(49,20),(49,87),(55,6),(55,36),(55,71),(55,101),(56,35),(56,72),(60,8),(60,12),(60,95),(60,99),(62,35),(62,44),(62,63),(62,72),(63,8),(63,99),(65,2),(65,105),(68,42),(68,65),(72,41),(72,66),(74,15),(74,18),(74,89),(74,92),(76,50),(76,57),(80,38),(80,69),(83,43),(83,64),(86,35),(86,52),(86,55),(86,72),(88,2),(88,43),(88,64),(88,105),(89,20),(89,87),(91,13),(91,94),(94,47),(94,60),(96,31),(96,76),(98,9),(98,98),(100,50),(100,57),(103,39),(103,68),(105,41),(105,66)]
def sourceImages : List Point := [point_71_10,point_71_10,point_79_42,point_25_96,point_25_96,point_79_42,point_89_76,point_23_60,point_23_60,point_89_76,point_60_87,point_60_87,point_29_88,point_29_88,point_6_85,point_32_97,point_32_97,point_6_85,point_9_32,point_62_94,point_62_94,point_9_32,point_21_81,point_21_81,point_57_75,point_57_75,point_35_60,point_35_60,point_15_34,point_68_101,point_68_101,point_15_34,point_73_80,point_74_50,point_74_50,point_73_80,point_94_19,point_70_38,point_70_38,point_94_19,point_89_31,point_89_31,point_24_39,point_24_39,point_40_69,point_40_69,point_104_69,point_104_69,point_64_79,point_64_79,point_59_91,point_71_97,point_71_97,point_59_91,point_61_35,point_61_35,point_95_82,point_55_48,point_55_48,point_95_82,point_23_47,point_42_84,point_42_84,point_23_47,point_30_29,point_30_29,point_93_74,point_93_74,point_19_90,point_19_90,point_97_27,point_97_27,point_20_35,point_24_68,point_24_68,point_20_35,point_61_72,point_61_72,point_69_76,point_69_76,point_22_50,point_22_50,point_17_95,point_80_46,point_80_46,point_17_95,point_11_50,point_105_98,point_105_98,point_11_50,point_68_6,point_68_6,point_1_63,point_1_63,point_79_65,point_79_65,point_49_60,point_49_60,point_53_14,point_53_14,point_70_69,point_70_69,point_26_35,point_26_35,point_59_16,point_59_16,point_4_97,point_4_97]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_55_48

theorem listed_source_points : sourcePairs.all (fun xy => decide (((16:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=108 ∧ 108=107+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 16*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,97),some (4,97)] := by decide +kernel

theorem coords_S : coords S=some (4,97) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (55,48) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(9:F)/(3*(9^2-48)),
    108*16*(9^2+16)/(3*(9^2-48)*45)) := by decide +kernel

theorem source_and_rm : (16:F)^2= -9*(9^2+144)/(9^2+16) ∧ (45:F)^2=3*(9^2-48) := by decide +kernel

theorem ordered_character : (16*((9:F)-4)^2/(9^2+16))^((107-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*107-4*(86):ℤ)=2*16^2 ∧ (86:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![61,28;36,46]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(45:F)⁻¹) • !![-2*9,9-12;2*9+24,2*9]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-16:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-16:F) • rmMatrix ≠ -((-16:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((216:ℕ) • T-(4:ℕ) • S)=(32:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=108 := by
  apply exact_order P 108 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 108 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (108+1), ell.val.Prime → ell.val ∣ 108 →
        multiple (108/ell.val) (some (55,48):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((16:ℕ) • P)=27 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 27 ∣ addOrderOf ((16:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (16:ℤ) • Q=(1:ℤ) • ((216:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (27:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (16:ℤ) • Q=(2*(16:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 27 ∣ addOrderOf ((16:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 16 27 r a hshadow hcleared hmod
def directSourcePairs : List (ℕ × ℕ) := (List.range 107).flatMap fun (x : ℕ) =>
  ((List.range 107).filter (fun (y : ℕ) => ((16:F)*x-(y:F)^2)^2=((x:F)^2+2)*((x:F)^2-8*x-2))).map (fun y => (x,y))
theorem independent_plane_census : directSourcePairs=sourcePairs := by decide +kernel
end Row9
namespace Row13
def sourcePairs : List (ℕ × ℕ) := [(2,29),(2,78),(3,14),(3,25),(3,82),(3,93),(5,23),(5,33),(5,74),(5,84),(6,25),(6,82),(14,9),(14,24),(14,83),(14,98),(18,46),(18,61),(23,52),(23,55),(25,47),(25,60),(27,1),(27,106),(29,9),(29,98),(32,8),(32,13),(32,94),(32,99),(33,38),(33,69),(34,2),(34,105),(39,24),(39,50),(39,57),(39,83),(41,14),(41,50),(41,57),(41,93),(43,33),(43,74),(46,4),(46,103),(49,3),(49,104),(53,39),(53,68),(55,43),(55,64),(58,17),(58,51),(58,56),(58,90),(60,15),(60,92),(62,11),(62,46),(62,61),(62,96),(68,23),(68,51),(68,56),(68,84),(72,11),(72,96),(74,6),(74,101),(76,22),(76,85),(80,49),(80,58),(83,33),(83,49),(83,58),(83,74),(86,5),(86,102),(87,2),(87,105),(89,30),(89,77),(91,5),(91,33),(91,74),(91,102),(94,11),(94,40),(94,67),(94,96),(96,16),(96,91),(98,44),(98,63),(100,34),(100,73),(101,11),(101,22),(101,85),(101,96),(103,20),(103,50),(103,57),(103,87)]
def sourceImages : List Point := [point_71_10,point_71_10,point_79_42,point_25_96,point_25_96,point_79_42,point_89_76,point_23_60,point_23_60,point_89_76,point_104_38,point_104_38,point_60_87,point_80_61,point_80_61,point_60_87,point_32_97,point_32_97,point_21_81,point_21_81,point_57_75,point_57_75,point_44_80,point_44_80,point_68_101,point_68_101,point_73_80,point_74_50,point_74_50,point_73_80,point_8_100,point_8_100,point_70_38,point_70_38,point_40_69,point_41_32,point_41_32,point_40_69,point_104_69,point_22_57,point_22_57,point_104_69,point_17_12,point_17_12,point_57_32,point_57_32,point_1_44,point_1_44,point_0_0,point_0_0,point_59_91,point_59_91,point_4_10,point_25_11,point_25_11,point_4_10,point_55_48,point_55_48,point_23_47,point_42_84,point_42_84,point_23_47,point_19_90,point_53_93,point_53_93,point_19_90,point_91_19,point_91_19,point_20_35,point_20_35,point_61_72,point_61_72,point_19_17,point_19_17,point_22_50,point_8_7,point_8_7,point_22_50,point_17_95,point_17_95,point_11_57,point_11_57,point_68_6,point_68_6,point_105_9,point_1_63,point_1_63,point_105_9,point_79_65,point_35_47,point_35_47,point_79_65,point_49_60,point_49_60,point_53_14,point_53_14,point_7_37,point_7_37,point_94_88,point_73_27,point_73_27,point_94_88,point_6_22,point_26_35,point_26_35,point_6_22,point_4_97,point_4_97]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_93_74

theorem listed_source_points : sourcePairs.all (fun xy => decide (((12:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=108 ∧ 108=107+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 12*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,97),some (4,97)] := by decide +kernel

theorem coords_S : coords S=some (11,50) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (93,74) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(13:F)/(3*(13^2-48)),
    108*12*(13^2+16)/(3*(13^2-48)*16)) := by decide +kernel

theorem source_and_rm : (12:F)^2= -13*(13^2+144)/(13^2+16) ∧ (16:F)^2=3*(13^2-48) := by decide +kernel

theorem ordered_character : (16*((13:F)-4)^2/(13^2+16))^((107-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*107-4*(206):ℤ)=2*4^2 ∧ (206:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![30,40;74,77]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(16:F)⁻¹) • !![-2*13,13-12;2*13+24,2*13]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(4:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (4:F) • rmMatrix ≠ -((4:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((216:ℕ) • T-(4:ℕ) • S)=(8:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=36 := by
  apply exact_order P 36 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 36 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (36+1), ell.val.Prime → ell.val ∣ 36 →
        multiple (36/ell.val) (some (93,74):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((4:ℕ) • P)=9 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 9 ∣ addOrderOf ((4:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (4:ℤ) • Q=(-1:ℤ) • ((216:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (9:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (4:ℤ) • Q=(2*(4:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 9 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 4 9 r a hshadow hcleared hmod
end Row13
namespace Row16
def sourcePairs : List (ℕ × ℕ) := [(2,4),(2,103),(5,12),(5,13),(5,94),(5,95),(6,22),(6,85),(7,11),(7,50),(7,57),(7,96),(14,51),(14,56),(16,18),(16,48),(16,59),(16,89),(18,51),(18,56),(19,40),(19,67),(23,6),(23,101),(27,13),(27,94),(28,50),(28,57),(32,32),(32,75),(34,21),(34,32),(34,75),(34,86),(37,46),(37,52),(37,55),(37,61),(39,26),(39,81),(41,28),(41,29),(41,78),(41,79),(43,5),(43,22),(43,85),(43,102),(49,47),(49,60),(53,48),(53,59),(55,17),(55,90),(57,17),(57,90),(58,32),(58,75),(60,33),(60,45),(60,62),(60,74),(65,14),(65,93),(68,1),(68,19),(68,88),(68,106),(72,26),(72,81),(74,1),(74,3),(74,104),(74,106),(76,14),(76,93),(77,33),(77,52),(77,55),(77,74),(80,10),(80,97),(83,35),(83,41),(83,66),(83,72),(86,12),(86,95),(89,50),(89,57),(94,42),(94,51),(94,56),(94,65),(96,51),(96,56),(98,32),(98,50),(98,57),(98,75),(100,25),(100,82),(101,25),(101,35),(101,72),(101,82)]
def sourceImages : List Point := [point_32_10,point_32_10,point_89_76,point_23_60,point_23_60,point_89_76,point_104_38,point_104_38,point_97_80,point_31_89,point_31_89,point_97_80,point_80_61,point_80_61,point_56_31,point_29_88,point_29_88,point_56_31,point_6_85,point_6_85,point_9_32,point_9_32,point_95_25,point_95_25,point_44_80,point_44_80,point_102_30,point_102_30,point_73_80,point_73_80,point_94_19,point_70_38,point_70_38,point_94_19,point_62_13,point_89_31,point_89_31,point_62_13,point_40_69,point_40_69,point_104_69,point_22_57,point_22_57,point_104_69,point_17_12,point_55_59,point_55_59,point_17_12,point_64_79,point_64_79,point_29_19,point_29_19,point_59_91,point_59_91,point_102_77,point_102_77,point_25_11,point_25_11,point_95_82,point_55_48,point_55_48,point_95_82,point_93_74,point_93_74,point_19_90,point_53_93,point_53_93,point_19_90,point_91_19,point_91_19,point_24_68,point_20_35,point_20_35,point_24_68,point_61_72,point_61_72,point_31_18,point_26_72,point_26_72,point_31_18,point_69_76,point_69_76,point_22_50,point_8_7,point_8_7,point_22_50,point_17_95,point_17_95,point_68_6,point_68_6,point_79_65,point_35_47,point_35_47,point_79_65,point_49_60,point_49_60,point_53_14,point_64_28,point_64_28,point_53_14,point_7_37,point_7_37,point_73_27,point_94_88,point_94_88,point_73_27,point_4_97,point_4_97]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_21_26

theorem listed_source_points : sourcePairs.all (fun xy => decide (((42:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=108 ∧ 108=107+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 42*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,97),some (4,97)] := by decide +kernel

theorem coords_S : coords S=some (42,84) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (21,26) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(16:F)/(3*(16^2-48)),
    108*42*(16^2+16)/(3*(16^2-48)*14)) := by decide +kernel

theorem source_and_rm : (42:F)^2= -16*(16^2+144)/(16^2+16) ∧ (14:F)^2=3*(16^2-48) := by decide +kernel

theorem ordered_character : (16*((16:F)-4)^2/(16^2+16))^((107-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*107-4*(-74):ℤ)=2*24^2 ∧ (-74:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![49,34;48,58]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(14:F)⁻¹) • !![-2*16,16-12;2*16+24,2*16]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-24:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-24:F) • rmMatrix ≠ -((-24:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((216:ℕ) • T-(4:ℕ) • S)=(48:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=108 := by
  apply exact_order P 108 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 108 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (108+1), ell.val.Prime → ell.val ∣ 108 →
        multiple (108/ell.val) (some (21,26):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((24:ℕ) • P)=9 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 9 ∣ addOrderOf ((24:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (24:ℤ) • Q=(1:ℤ) • ((216:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (9:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (24:ℤ) • Q=(2*(24:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 9 ∣ addOrderOf ((24:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 24 9 r a hshadow hcleared hmod
end Row16
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P107
