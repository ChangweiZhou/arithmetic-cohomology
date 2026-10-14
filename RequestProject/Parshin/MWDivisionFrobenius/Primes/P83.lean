import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P83
open Finite
local instance : Fact (Nat.Prime 83) := ⟨by decide +kernel⟩
abbrev F := ZMod 83
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_1_33 : Point := lift (some (1,33)) smooth (by decide +kernel)
def point_1_50 : Point := lift (some (1,50)) smooth (by decide +kernel)
def point_2_21 : Point := lift (some (2,21)) smooth (by decide +kernel)
def point_2_62 : Point := lift (some (2,62)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_73 : Point := lift (some (4,73)) smooth (by decide +kernel)
def point_5_2 : Point := lift (some (5,2)) smooth (by decide +kernel)
def point_5_81 : Point := lift (some (5,81)) smooth (by decide +kernel)
def point_6_41 : Point := lift (some (6,41)) smooth (by decide +kernel)
def point_6_42 : Point := lift (some (6,42)) smooth (by decide +kernel)
def point_8_13 : Point := lift (some (8,13)) smooth (by decide +kernel)
def point_8_70 : Point := lift (some (8,70)) smooth (by decide +kernel)
def point_9_35 : Point := lift (some (9,35)) smooth (by decide +kernel)
def point_9_48 : Point := lift (some (9,48)) smooth (by decide +kernel)
def point_10_29 : Point := lift (some (10,29)) smooth (by decide +kernel)
def point_10_54 : Point := lift (some (10,54)) smooth (by decide +kernel)
def point_12_33 : Point := lift (some (12,33)) smooth (by decide +kernel)
def point_12_50 : Point := lift (some (12,50)) smooth (by decide +kernel)
def point_14_52 : Point := lift (some (14,52)) smooth (by decide +kernel)
def point_16_16 : Point := lift (some (16,16)) smooth (by decide +kernel)
def point_16_67 : Point := lift (some (16,67)) smooth (by decide +kernel)
def point_17_13 : Point := lift (some (17,13)) smooth (by decide +kernel)
def point_17_70 : Point := lift (some (17,70)) smooth (by decide +kernel)
def point_23_16 : Point := lift (some (23,16)) smooth (by decide +kernel)
def point_23_67 : Point := lift (some (23,67)) smooth (by decide +kernel)
def point_26_31 : Point := lift (some (26,31)) smooth (by decide +kernel)
def point_26_52 : Point := lift (some (26,52)) smooth (by decide +kernel)
def point_35_14 : Point := lift (some (35,14)) smooth (by decide +kernel)
def point_35_69 : Point := lift (some (35,69)) smooth (by decide +kernel)
def point_41_63 : Point := lift (some (41,63)) smooth (by decide +kernel)
def point_43_52 : Point := lift (some (43,52)) smooth (by decide +kernel)
def point_44_16 : Point := lift (some (44,16)) smooth (by decide +kernel)
def point_44_67 : Point := lift (some (44,67)) smooth (by decide +kernel)
def point_45_8 : Point := lift (some (45,8)) smooth (by decide +kernel)
def point_45_75 : Point := lift (some (45,75)) smooth (by decide +kernel)
def point_46_15 : Point := lift (some (46,15)) smooth (by decide +kernel)
def point_46_68 : Point := lift (some (46,68)) smooth (by decide +kernel)
def point_47_9 : Point := lift (some (47,9)) smooth (by decide +kernel)
def point_49_8 : Point := lift (some (49,8)) smooth (by decide +kernel)
def point_49_75 : Point := lift (some (49,75)) smooth (by decide +kernel)
def point_50_28 : Point := lift (some (50,28)) smooth (by decide +kernel)
def point_50_55 : Point := lift (some (50,55)) smooth (by decide +kernel)
def point_51_12 : Point := lift (some (51,12)) smooth (by decide +kernel)
def point_51_71 : Point := lift (some (51,71)) smooth (by decide +kernel)
def point_52_15 : Point := lift (some (52,15)) smooth (by decide +kernel)
def point_53_28 : Point := lift (some (53,28)) smooth (by decide +kernel)
def point_53_55 : Point := lift (some (53,55)) smooth (by decide +kernel)
def point_54_1 : Point := lift (some (54,1)) smooth (by decide +kernel)
def point_54_82 : Point := lift (some (54,82)) smooth (by decide +kernel)
def point_55_17 : Point := lift (some (55,17)) smooth (by decide +kernel)
def point_55_66 : Point := lift (some (55,66)) smooth (by decide +kernel)
def point_56_34 : Point := lift (some (56,34)) smooth (by decide +kernel)
def point_56_49 : Point := lift (some (56,49)) smooth (by decide +kernel)
def point_58_13 : Point := lift (some (58,13)) smooth (by decide +kernel)
def point_58_70 : Point := lift (some (58,70)) smooth (by decide +kernel)
def point_59_30 : Point := lift (some (59,30)) smooth (by decide +kernel)
def point_59_53 : Point := lift (some (59,53)) smooth (by decide +kernel)
def point_61_39 : Point := lift (some (61,39)) smooth (by decide +kernel)
def point_62_26 : Point := lift (some (62,26)) smooth (by decide +kernel)
def point_62_57 : Point := lift (some (62,57)) smooth (by decide +kernel)
def point_63_28 : Point := lift (some (63,28)) smooth (by decide +kernel)
def point_63_55 : Point := lift (some (63,55)) smooth (by decide +kernel)
def point_64_5 : Point := lift (some (64,5)) smooth (by decide +kernel)
def point_64_78 : Point := lift (some (64,78)) smooth (by decide +kernel)
def point_65_27 : Point := lift (some (65,27)) smooth (by decide +kernel)
def point_65_56 : Point := lift (some (65,56)) smooth (by decide +kernel)
def point_68_15 : Point := lift (some (68,15)) smooth (by decide +kernel)
def point_72_8 : Point := lift (some (72,8)) smooth (by decide +kernel)
def point_72_75 : Point := lift (some (72,75)) smooth (by decide +kernel)
def point_76_3 : Point := lift (some (76,3)) smooth (by decide +kernel)
def point_76_80 : Point := lift (some (76,80)) smooth (by decide +kernel)
def point_80_19 : Point := lift (some (80,19)) smooth (by decide +kernel)
def point_80_64 : Point := lift (some (80,64)) smooth (by decide +kernel)
def T : Point := point_4_73
theorem coords_T : coords T=some (4,73) := by decide +kernel
namespace Row1
def sourcePairs : List (ℕ × ℕ) := [(6,1),(6,82),(9,26),(9,57),(11,29),(11,54),(14,11),(14,39),(14,44),(14,72),(18,24),(18,59),(22,3),(22,80),(23,21),(23,35),(23,48),(23,62),(24,6),(24,32),(24,51),(24,77),(28,12),(28,22),(28,61),(28,71),(31,16),(31,31),(31,52),(31,67),(34,6),(34,39),(34,44),(34,77),(35,27),(35,56),(41,2),(41,81),(43,10),(43,30),(43,53),(43,73),(47,23),(47,60),(50,0),(50,24),(50,59),(52,10),(52,29),(52,54),(52,73),(57,1),(57,20),(57,63),(57,82),(59,14),(59,69),(62,35),(62,48),(65,11),(65,72),(66,13),(66,16),(66,67),(66,70),(69,0),(70,34),(70,49),(72,12),(72,31),(72,52),(72,71),(75,41),(75,42),(79,15),(79,37),(79,46),(79,68),(81,14),(81,69),(82,26),(82,57)]
def sourceImages : List Point := [point_51_71,point_51_71,point_64_5,point_64_5,point_68_15,point_68_15,point_5_81,point_52_15,point_52_15,point_5_81,point_16_67,point_16_67,point_56_49,point_56_49,point_41_63,point_64_78,point_64_78,point_41_63,point_72_8,point_76_3,point_76_3,point_72_8,point_6_41,point_2_62,point_2_62,point_6_41,point_76_80,point_14_52,point_14_52,point_76_80,point_72_75,point_35_14,point_35_14,point_72_75,point_63_55,point_63_55,point_23_16,point_23_16,point_1_50,point_16_16,point_16_16,point_1_50,point_58_70,point_58_70,point_49_8,point_10_54,point_10_54,point_43_52,point_46_68,point_46_68,point_43_52,point_54_82,point_62_57,point_62_57,point_54_82,point_56_34,point_56_34,point_51_12,point_51_12,point_1_33,point_1_33,point_55_66,point_53_28,point_53_28,point_55_66,point_6_42,point_8_70,point_8_70,point_17_13,point_65_56,point_65_56,point_17_13,point_46_15,point_46_15,point_53_55,point_62_26,point_62_26,point_53_55,point_45_8,point_45_8,point_65_27,point_65_27,point_4_73,point_4_73]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_54_82

theorem listed_source_points : sourcePairs.all (fun xy => decide (((29:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=84 ∧ 84=83+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 29*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,73),some (4,73)] := by decide +kernel

theorem coords_S : coords S=some (54,1) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (54,82) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(1:F)/(3*(1^2-48)),
    108*29*(1^2+16)/(3*(1^2-48)*5)) := by decide +kernel

theorem source_and_rm : (29:F)^2= -1*(1^2+144)/(1^2+16) ∧ (5:F)^2=3*(1^2-48) := by decide +kernel

theorem ordered_character : (16*((1:F)-4)^2/(1^2+16))^((83-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*83-4*(164):ℤ)=2*2^2 ∧ (164:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![17,52;28,66]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(5:F)⁻¹) • !![-2*1,1-12;2*1+24,2*1]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(2:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (2:F) • rmMatrix ≠ -((2:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((168:ℕ) • T-(4:ℕ) • S)=(4:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=84 := by
  apply exact_order P 84 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 84 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (84+1), ell.val.Prime → ell.val ∣ 84 →
        multiple (84/ell.val) (some (54,82):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((2:ℕ) • P)=42 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 21 ∣ addOrderOf ((2:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (2:ℤ) • Q=(1:ℤ) • ((168:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (21:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2:ℤ) • Q=(2*(2:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 21 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 2 21 r a hshadow hcleared hmod
end Row1
namespace Row8
def sourcePairs : List (ℕ × ℕ) := [(6,11),(6,72),(14,8),(14,75),(18,8),(18,75),(22,11),(22,36),(22,47),(22,72),(24,28),(24,55),(27,12),(27,71),(28,11),(28,14),(28,69),(28,72),(31,19),(31,30),(31,53),(31,64),(34,32),(34,51),(35,11),(35,72),(40,28),(40,55),(41,3),(41,80),(47,15),(47,68),(48,1),(48,82),(49,12),(49,71),(50,9),(50,74),(51,16),(51,67),(52,24),(52,59),(57,26),(57,57),(59,35),(59,41),(59,42),(59,48),(65,29),(65,54),(66,16),(66,29),(66,54),(66,67),(68,23),(68,35),(68,48),(68,60),(69,18),(69,65),(70,37),(70,46),(72,18),(72,65),(74,24),(74,59),(75,33),(75,50),(78,5),(78,78),(79,4),(79,9),(79,74),(79,79),(80,19),(80,40),(80,43),(80,64),(81,17),(81,66),(82,40),(82,43)]
def sourceImages : List Point := [point_44_16,point_44_16,point_5_81,point_5_81,point_16_67,point_16_67,point_56_49,point_8_13,point_8_13,point_56_49,point_76_3,point_76_3,point_80_19,point_80_19,point_2_62,point_6_41,point_6_41,point_2_62,point_76_80,point_14_52,point_14_52,point_76_80,point_72_75,point_72_75,point_26_31,point_26_31,point_44_67,point_44_67,point_23_16,point_23_16,point_58_70,point_58_70,point_59_53,point_59_53,point_2_21,point_2_21,point_49_8,point_49_8,point_61_39,point_61_39,point_43_52,point_43_52,point_54_82,point_54_82,point_35_69,point_56_34,point_56_34,point_35_69,point_63_28,point_63_28,point_55_66,point_53_28,point_53_28,point_55_66,point_26_52,point_10_29,point_10_29,point_26_52,point_80_64,point_80_64,point_8_70,point_8_70,point_65_56,point_65_56,point_17_70,point_17_70,point_50_55,point_50_55,point_4_10,point_4_10,point_53_55,point_62_26,point_62_26,point_53_55,point_9_35,point_12_50,point_12_50,point_9_35,point_50_28,point_50_28,point_23_67,point_23_67,point_4_73,point_4_73]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_59_30

theorem listed_source_points : sourcePairs.all (fun xy => decide (((19:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=84 ∧ 84=83+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 19*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,73),some (4,73)] := by decide +kernel

theorem coords_S : coords S=some (64,5) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (59,30) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(8:F)/(3*(8^2-48)),
    108*19*(8^2+16)/(3*(8^2-48)*31)) := by decide +kernel

theorem source_and_rm : (19:F)^2= -8*(8^2+144)/(8^2+16) ∧ (31:F)^2=3*(8^2-48) := by decide +kernel

theorem ordered_character : (16*((8:F)-4)^2/(8^2+16))^((83-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*83-4*(148):ℤ)=2*6^2 ∧ (148:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![31,70;47,52]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(31:F)⁻¹) • !![-2*8,8-12;2*8+24,2*8]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(6:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (6:F) • rmMatrix ≠ -((6:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((168:ℕ) • T-(4:ℕ) • S)=(12:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=21 := by
  apply exact_order P 21 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 21 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (21+1), ell.val.Prime → ell.val ∣ 21 →
        multiple (21/ell.val) (some (59,30):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((6:ℕ) • P)=7 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 7 ∣ addOrderOf ((6:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (6:ℤ) • Q=(-1:ℤ) • ((168:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (7:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (6:ℤ) • Q=(2*(6:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 7 ∣ addOrderOf ((6:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 6 7 r a hshadow hcleared hmod
end Row8
namespace Row9
def sourcePairs : List (ℕ × ℕ) := [(9,18),(9,65),(10,12),(10,24),(10,59),(10,71),(11,17),(11,66),(18,11),(18,72),(19,37),(19,46),(22,33),(22,50),(23,41),(23,42),(24,11),(24,14),(24,69),(24,72),(25,8),(25,75),(28,4),(28,79),(31,4),(31,79),(34,4),(34,5),(34,78),(34,79),(35,12),(35,71),(43,22),(43,61),(47,6),(47,32),(47,51),(47,77),(48,30),(48,53),(49,8),(49,12),(49,71),(49,75),(51,15),(51,25),(51,58),(51,68),(52,7),(52,76),(57,20),(57,63),(58,35),(58,48),(59,30),(59,32),(59,51),(59,53),(65,24),(65,28),(65,55),(65,59),(68,5),(68,78),(69,13),(69,20),(69,63),(69,70),(70,22),(70,61),(75,17),(75,31),(75,52),(75,66),(78,40),(78,43),(79,23),(79,60),(80,12),(80,71),(81,4),(81,79)]
def sourceImages : List Point := [point_64_5,point_64_5,point_55_17,point_5_2,point_5_2,point_55_17,point_9_48,point_9_48,point_16_67,point_16_67,point_49_75,point_49_75,point_8_13,point_8_13,point_41_63,point_41_63,point_72_8,point_76_3,point_76_3,point_72_8,point_58_13,point_58_13,point_2_62,point_2_62,point_14_52,point_14_52,point_35_14,point_72_75,point_72_75,point_35_14,point_63_55,point_63_55,point_1_50,point_1_50,point_54_1,point_58_70,point_58_70,point_54_1,point_59_53,point_59_53,point_2_21,point_45_75,point_45_75,point_2_21,point_12_33,point_61_39,point_61_39,point_12_33,point_43_52,point_43_52,point_54_82,point_54_82,point_47_9,point_47_9,point_35_69,point_56_34,point_56_34,point_35_69,point_1_33,point_63_28,point_63_28,point_1_33,point_26_52,point_26_52,point_80_64,point_6_42,point_6_42,point_80_64,point_8_70,point_8_70,point_50_55,point_46_15,point_46_15,point_50_55,point_4_10,point_4_10,point_53_55,point_53_55,point_9_35,point_9_35,point_45_8,point_45_8,point_4_73,point_4_73]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_2_62

theorem listed_source_points : sourcePairs.all (fun xy => decide (((36:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=84 ∧ 84=83+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 36*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,73),some (4,73)] := by decide +kernel

theorem coords_S : coords S=some (4,10) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (2,62) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(9:F)/(3*(9^2-48)),
    108*36*(9^2+16)/(3*(9^2-48)*4)) := by decide +kernel

theorem source_and_rm : (36:F)^2= -9*(9^2+144)/(9^2+16) ∧ (4:F)^2=3*(9^2-48) := by decide +kernel

theorem ordered_character : (16*((9:F)-4)^2/(9^2+16))^((83-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*83-4*(134):ℤ)=2*8^2 ∧ (134:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![65,80;42,18]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(4:F)⁻¹) • !![-2*9,9-12;2*9+24,2*9]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-8:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-8:F) • rmMatrix ≠ -((-8:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((168:ℕ) • T-(4:ℕ) • S)=(16:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=28 := by
  apply exact_order P 28 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 28 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (28+1), ell.val.Prime → ell.val ∣ 28 →
        multiple (28/ell.val) (some (2,62):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((8:ℕ) • P)=7 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 7 ∣ addOrderOf ((8:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (8:ℤ) • Q=(1:ℤ) • ((168:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (7:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (8:ℤ) • Q=(2*(8:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 7 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 8 7 r a hshadow hcleared hmod
end Row9
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P83
