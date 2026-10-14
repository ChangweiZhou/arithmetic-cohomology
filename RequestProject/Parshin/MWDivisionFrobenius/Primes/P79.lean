import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P79
open Finite
local instance : Fact (Nat.Prime 79) := ⟨by decide +kernel⟩
abbrev F := ZMod 79
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_1_22 : Point := lift (some (1,22)) smooth (by decide +kernel)
def point_1_57 : Point := lift (some (1,57)) smooth (by decide +kernel)
def point_2_37 : Point := lift (some (2,37)) smooth (by decide +kernel)
def point_2_42 : Point := lift (some (2,42)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_69 : Point := lift (some (4,69)) smooth (by decide +kernel)
def point_7_13 : Point := lift (some (7,13)) smooth (by decide +kernel)
def point_7_66 : Point := lift (some (7,66)) smooth (by decide +kernel)
def point_8_30 : Point := lift (some (8,30)) smooth (by decide +kernel)
def point_8_49 : Point := lift (some (8,49)) smooth (by decide +kernel)
def point_9_39 : Point := lift (some (9,39)) smooth (by decide +kernel)
def point_9_40 : Point := lift (some (9,40)) smooth (by decide +kernel)
def point_11_18 : Point := lift (some (11,18)) smooth (by decide +kernel)
def point_12_16 : Point := lift (some (12,16)) smooth (by decide +kernel)
def point_12_63 : Point := lift (some (12,63)) smooth (by decide +kernel)
def point_13_55 : Point := lift (some (13,55)) smooth (by decide +kernel)
def point_14_37 : Point := lift (some (14,37)) smooth (by decide +kernel)
def point_17_57 : Point := lift (some (17,57)) smooth (by decide +kernel)
def point_21_7 : Point := lift (some (21,7)) smooth (by decide +kernel)
def point_21_72 : Point := lift (some (21,72)) smooth (by decide +kernel)
def point_22_24 : Point := lift (some (22,24)) smooth (by decide +kernel)
def point_22_55 : Point := lift (some (22,55)) smooth (by decide +kernel)
def point_23_34 : Point := lift (some (23,34)) smooth (by decide +kernel)
def point_23_45 : Point := lift (some (23,45)) smooth (by decide +kernel)
def point_25_34 : Point := lift (some (25,34)) smooth (by decide +kernel)
def point_25_45 : Point := lift (some (25,45)) smooth (by decide +kernel)
def point_27_27 : Point := lift (some (27,27)) smooth (by decide +kernel)
def point_27_52 : Point := lift (some (27,52)) smooth (by decide +kernel)
def point_28_59 : Point := lift (some (28,59)) smooth (by decide +kernel)
def point_29_9 : Point := lift (some (29,9)) smooth (by decide +kernel)
def point_29_70 : Point := lift (some (29,70)) smooth (by decide +kernel)
def point_31_34 : Point := lift (some (31,34)) smooth (by decide +kernel)
def point_31_45 : Point := lift (some (31,45)) smooth (by decide +kernel)
def point_33_17 : Point := lift (some (33,17)) smooth (by decide +kernel)
def point_33_62 : Point := lift (some (33,62)) smooth (by decide +kernel)
def point_34_30 : Point := lift (some (34,30)) smooth (by decide +kernel)
def point_37_30 : Point := lift (some (37,30)) smooth (by decide +kernel)
def point_37_49 : Point := lift (some (37,49)) smooth (by decide +kernel)
def point_38_25 : Point := lift (some (38,25)) smooth (by decide +kernel)
def point_38_54 : Point := lift (some (38,54)) smooth (by decide +kernel)
def point_39_5 : Point := lift (some (39,5)) smooth (by decide +kernel)
def point_39_74 : Point := lift (some (39,74)) smooth (by decide +kernel)
def point_43_5 : Point := lift (some (43,5)) smooth (by decide +kernel)
def point_43_74 : Point := lift (some (43,74)) smooth (by decide +kernel)
def point_44_55 : Point := lift (some (44,55)) smooth (by decide +kernel)
def point_47_19 : Point := lift (some (47,19)) smooth (by decide +kernel)
def point_47_60 : Point := lift (some (47,60)) smooth (by decide +kernel)
def point_49_8 : Point := lift (some (49,8)) smooth (by decide +kernel)
def point_49_71 : Point := lift (some (49,71)) smooth (by decide +kernel)
def point_53_26 : Point := lift (some (53,26)) smooth (by decide +kernel)
def point_53_53 : Point := lift (some (53,53)) smooth (by decide +kernel)
def point_55_38 : Point := lift (some (55,38)) smooth (by decide +kernel)
def point_55_41 : Point := lift (some (55,41)) smooth (by decide +kernel)
def point_59_6 : Point := lift (some (59,6)) smooth (by decide +kernel)
def point_60_1 : Point := lift (some (60,1)) smooth (by decide +kernel)
def point_60_78 : Point := lift (some (60,78)) smooth (by decide +kernel)
def point_61_22 : Point := lift (some (61,22)) smooth (by decide +kernel)
def point_61_57 : Point := lift (some (61,57)) smooth (by decide +kernel)
def point_63_37 : Point := lift (some (63,37)) smooth (by decide +kernel)
def point_63_42 : Point := lift (some (63,42)) smooth (by decide +kernel)
def point_64_19 : Point := lift (some (64,19)) smooth (by decide +kernel)
def point_64_60 : Point := lift (some (64,60)) smooth (by decide +kernel)
def point_69_4 : Point := lift (some (69,4)) smooth (by decide +kernel)
def point_69_75 : Point := lift (some (69,75)) smooth (by decide +kernel)
def point_73_21 : Point := lift (some (73,21)) smooth (by decide +kernel)
def point_73_58 : Point := lift (some (73,58)) smooth (by decide +kernel)
def point_74_15 : Point := lift (some (74,15)) smooth (by decide +kernel)
def point_74_64 : Point := lift (some (74,64)) smooth (by decide +kernel)
def point_76_5 : Point := lift (some (76,5)) smooth (by decide +kernel)
def point_76_74 : Point := lift (some (76,74)) smooth (by decide +kernel)
def T : Point := point_4_69
theorem coords_T : coords T=some (4,69) := by decide +kernel
namespace Row2
def sourcePairs : List (ℕ × ℕ) := [(1,27),(1,52),(6,4),(6,75),(8,19),(8,34),(8,45),(8,60),(10,28),(10,37),(10,42),(10,51),(11,1),(11,10),(11,69),(11,78),(12,13),(12,31),(12,48),(12,66),(15,33),(15,46),(21,2),(21,14),(21,65),(21,77),(22,6),(22,18),(22,61),(22,73),(23,3),(23,76),(25,17),(25,62),(29,9),(29,70),(31,30),(31,49),(34,18),(34,61),(36,2),(36,77),(44,8),(44,71),(45,0),(45,13),(45,66),(46,36),(46,43),(51,30),(51,49),(53,25),(53,54),(54,0),(55,16),(55,63),(58,34),(58,45),(62,7),(62,72),(67,17),(67,62),(68,26),(68,31),(68,48),(68,53),(69,9),(69,70),(70,39),(70,40),(71,9),(71,70),(75,22),(75,57),(76,9),(76,70),(78,3),(78,76)]
def sourceImages : List Point := [point_69_75,point_69_75,point_1_22,point_1_22,point_37_49,point_74_64,point_74_64,point_37_49,point_38_54,point_22_24,point_22_24,point_38_54,point_4_10,point_73_21,point_73_21,point_4_10,point_9_39,point_8_49,point_8_49,point_9_39,point_59_6,point_59_6,point_29_9,point_12_16,point_12_16,point_29_9,point_33_62,point_47_19,point_47_19,point_33_62,point_28_59,point_28_59,point_12_63,point_12_63,point_60_78,point_60_78,point_63_37,point_63_37,point_49_71,point_49_71,point_39_5,point_39_5,point_1_57,point_1_57,point_76_74,point_31_34,point_31_34,point_25_34,point_25_34,point_63_42,point_63_42,point_25_45,point_25_45,point_34_30,point_38_25,point_38_25,point_69_4,point_69_4,point_27_52,point_27_52,point_64_60,point_64_60,point_55_41,point_31_45,point_31_45,point_55_41,point_64_19,point_64_19,point_44_55,point_44_55,point_43_5,point_43_5,point_9_40,point_9_40,point_8_30,point_8_30,point_37_30,point_37_30,point_4_69,point_4_69]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_74_64

theorem listed_source_points : sourcePairs.all (fun xy => decide (((1:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=80 ∧ 80=79+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 1*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,69),some (4,69)] := by decide +kernel

theorem coords_S : coords S=some (28,20) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (74,64) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(2:F)/(3*(2^2-48)),
    108*1*(2^2+16)/(3*(2^2-48)*37)) := by decide +kernel

theorem source_and_rm : (1:F)^2= -2*(2^2+144)/(2^2+16) ∧ (37:F)^2=3*(2^2-48) := by decide +kernel

theorem ordered_character : (16*((2:F)-4)^2/(2^2+16))^((79-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*79-4*(60):ℤ)=2*14^2 ∧ (60:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![27,28;48,52]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(37:F)⁻¹) • !![-2*2,2-12;2*2+24,2*2]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-14:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-14:F) • rmMatrix ≠ -((-14:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((160:ℕ) • T-(4:ℕ) • S)=(28:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=80 := by
  apply exact_order P 80 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 80 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (80+1), ell.val.Prime → ell.val ∣ 80 →
        multiple (80/ell.val) (some (74,64):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((14:ℕ) • P)=40 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 5 ∣ addOrderOf ((14:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (14:ℤ) • Q=(-1:ℤ) • ((160:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (14:ℤ) • Q=(2*(14:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((14:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 14 5 r a hshadow hcleared hmod
end Row2
namespace Row5
def sourcePairs : List (ℕ × ℕ) := [(1,10),(1,69),(3,21),(3,58),(12,7),(12,72),(15,31),(15,48),(18,2),(18,77),(21,15),(21,38),(21,41),(21,64),(22,24),(22,55),(25,28),(25,51),(29,8),(29,22),(29,57),(29,71),(31,19),(31,60),(34,2),(34,30),(34,49),(34,77),(36,27),(36,52),(39,23),(39,39),(39,40),(39,56),(44,14),(44,65),(45,15),(45,64),(46,35),(46,44),(47,11),(47,27),(47,52),(47,68),(51,37),(51,42),(53,28),(53,51),(54,2),(54,77),(55,16),(55,37),(55,42),(55,63),(60,2),(60,9),(60,70),(60,77),(64,35),(64,44),(67,4),(67,21),(67,58),(67,75),(68,13),(68,66),(69,29),(69,50),(70,25),(70,54),(75,7),(75,72),(76,25),(76,33),(76,46),(76,54),(78,12),(78,67)]
def sourceImages : List Point := [point_69_75,point_69_75,point_21_72,point_21_72,point_8_49,point_8_49,point_27_27,point_27_27,point_2_42,point_2_42,point_29_9,point_12_16,point_12_16,point_29_9,point_33_62,point_33_62,point_39_74,point_39_74,point_33_17,point_60_78,point_60_78,point_33_17,point_63_37,point_63_37,point_23_34,point_49_71,point_49_71,point_23_34,point_7_66,point_7_66,point_22_55,point_0_0,point_0_0,point_22_55,point_1_57,point_1_57,point_31_34,point_31_34,point_11_18,point_11_18,point_17_57,point_29_70,point_29_70,point_17_57,point_63_42,point_63_42,point_25_45,point_25_45,point_34_30,point_34_30,point_2_37,point_38_25,point_38_25,point_2_37,point_60_1,point_61_22,point_61_22,point_60_1,point_53_53,point_53_53,point_64_60,point_49_8,point_49_8,point_64_60,point_55_41,point_55_41,point_64_19,point_64_19,point_44_55,point_44_55,point_23_45,point_23_45,point_8_30,point_13_55,point_13_55,point_8_30,point_47_60,point_47_60,point_4_69,point_4_69]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_7_13

theorem listed_source_points : sourcePairs.all (fun xy => decide (((4:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=80 ∧ 80=79+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 4*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,69),some (4,69)] := by decide +kernel

theorem coords_S : coords S=some (25,45) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (7,13) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(5:F)/(3*(5^2-48)),
    108*4*(5^2+16)/(3*(5^2-48)*22)) := by decide +kernel

theorem source_and_rm : (4:F)^2= -5*(5^2+144)/(5^2+16) ∧ (22:F)^2=3*(5^2-48) := by decide +kernel

theorem ordered_character : (16*((5:F)-4)^2/(5^2+16))^((79-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*79-4*(30):ℤ)=2*16^2 ∧ (30:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![18,60;2,61]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(22:F)⁻¹) • !![-2*5,5-12;2*5+24,2*5]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(16:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (16:F) • rmMatrix ≠ -((16:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((160:ℕ) • T-(4:ℕ) • S)=(32:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=80 := by
  apply exact_order P 80 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 80 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (80+1), ell.val.Prime → ell.val ∣ 80 →
        multiple (80/ell.val) (some (7,13):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((16:ℕ) • P)=5 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 5 ∣ addOrderOf ((16:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (16:ℤ) • Q=(-1:ℤ) • ((160:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (16:ℤ) • Q=(2*(16:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((16:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 16 5 r a hshadow hcleared hmod
end Row5
namespace Row12
def sourcePairs : List (ℕ × ℕ) := [(1,20),(1,59),(3,10),(3,36),(3,43),(3,69),(8,23),(8,56),(10,21),(10,58),(12,37),(12,42),(15,21),(15,58),(21,20),(21,34),(21,45),(21,59),(23,21),(23,27),(23,52),(23,58),(25,7),(25,72),(31,34),(31,45),(34,13),(34,66),(36,7),(36,72),(39,13),(39,21),(39,58),(39,66),(44,0),(44,35),(44,44),(45,18),(45,32),(45,47),(45,61),(46,34),(46,45),(47,16),(47,63),(51,6),(51,73),(53,0),(58,2),(58,39),(58,40),(58,77),(60,23),(60,56),(62,18),(62,61),(64,26),(64,53),(67,15),(67,64),(68,16),(68,34),(68,45),(68,63),(69,20),(69,59),(70,22),(70,57),(71,29),(71,50),(75,20),(75,59),(76,18),(76,27),(76,52),(76,61),(78,15),(78,64)]
def sourceImages : List Point := [point_7_13,point_7_13,point_21_72,point_55_38,point_55_38,point_21_72,point_37_49,point_37_49,point_38_54,point_38_54,point_9_39,point_9_39,point_27_27,point_27_27,point_12_16,point_29_9,point_29_9,point_12_16,point_14_37,point_28_59,point_28_59,point_14_37,point_39_74,point_39_74,point_63_37,point_63_37,point_49_71,point_49_71,point_39_5,point_39_5,point_0_0,point_22_55,point_22_55,point_0_0,point_21_7,point_1_57,point_1_57,point_31_34,point_76_74,point_76_74,point_31_34,point_25_34,point_25_34,point_17_57,point_17_57,point_43_74,point_43_74,point_25_45,point_69_4,point_61_57,point_61_57,point_69_4,point_61_22,point_61_22,point_27_52,point_27_52,point_74_15,point_74_15,point_49_8,point_49_8,point_31_45,point_55_41,point_55_41,point_31_45,point_76_5,point_76_5,point_73_58,point_73_58,point_53_26,point_53_26,point_9_40,point_9_40,point_13_55,point_8_30,point_8_30,point_13_55,point_37_30,point_37_30,point_4_69,point_4_69]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_73_21

theorem listed_source_points : sourcePairs.all (fun xy => decide (((22:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=80 ∧ 80=79+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 22*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,69),some (4,69)] := by decide +kernel

theorem coords_S : coords S=some (55,41) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (73,21) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(12:F)/(3*(12^2-48)),
    108*22*(12^2+16)/(3*(12^2-48)*29)) := by decide +kernel

theorem source_and_rm : (22:F)^2= -12*(12^2+144)/(12^2+16) ∧ (29:F)^2=3*(12^2-48) := by decide +kernel

theorem ordered_character : (16*((12:F)-4)^2/(12^2+16))^((79-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*79-4*(126):ℤ)=2*8^2 ∧ (126:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![36,0;7,43]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(29:F)⁻¹) • !![-2*12,12-12;2*12+24,2*12]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(8:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (8:F) • rmMatrix ≠ -((8:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((160:ℕ) • T-(4:ℕ) • S)=(16:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=20 := by
  apply exact_order P 20 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 20 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (20+1), ell.val.Prime → ell.val ∣ 20 →
        multiple (20/ell.val) (some (73,21):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((8:ℕ) • P)=5 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 5 ∣ addOrderOf ((8:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (8:ℤ) • Q=(1:ℤ) • ((160:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (8:ℤ) • Q=(2*(8:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 8 5 r a hshadow hcleared hmod
end Row12
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P79
