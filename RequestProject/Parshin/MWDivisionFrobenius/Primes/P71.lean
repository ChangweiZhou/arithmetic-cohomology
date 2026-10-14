import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P71
open Finite
local instance : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
abbrev F := ZMod 71
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_1_9 : Point := lift (some (1,9)) smooth (by decide +kernel)
def point_1_62 : Point := lift (some (1,62)) smooth (by decide +kernel)
def point_3_14 : Point := lift (some (3,14)) smooth (by decide +kernel)
def point_3_57 : Point := lift (some (3,57)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_61 : Point := lift (some (4,61)) smooth (by decide +kernel)
def point_6_25 : Point := lift (some (6,25)) smooth (by decide +kernel)
def point_6_46 : Point := lift (some (6,46)) smooth (by decide +kernel)
def point_8_67 : Point := lift (some (8,67)) smooth (by decide +kernel)
def point_9_61 : Point := lift (some (9,61)) smooth (by decide +kernel)
def point_10_5 : Point := lift (some (10,5)) smooth (by decide +kernel)
def point_10_66 : Point := lift (some (10,66)) smooth (by decide +kernel)
def point_11_9 : Point := lift (some (11,9)) smooth (by decide +kernel)
def point_11_62 : Point := lift (some (11,62)) smooth (by decide +kernel)
def point_14_32 : Point := lift (some (14,32)) smooth (by decide +kernel)
def point_14_39 : Point := lift (some (14,39)) smooth (by decide +kernel)
def point_17_5 : Point := lift (some (17,5)) smooth (by decide +kernel)
def point_17_66 : Point := lift (some (17,66)) smooth (by decide +kernel)
def point_18_32 : Point := lift (some (18,32)) smooth (by decide +kernel)
def point_18_39 : Point := lift (some (18,39)) smooth (by decide +kernel)
def point_19_1 : Point := lift (some (19,1)) smooth (by decide +kernel)
def point_19_70 : Point := lift (some (19,70)) smooth (by decide +kernel)
def point_20_21 : Point := lift (some (20,21)) smooth (by decide +kernel)
def point_20_50 : Point := lift (some (20,50)) smooth (by decide +kernel)
def point_22_14 : Point := lift (some (22,14)) smooth (by decide +kernel)
def point_22_57 : Point := lift (some (22,57)) smooth (by decide +kernel)
def point_23_34 : Point := lift (some (23,34)) smooth (by decide +kernel)
def point_23_37 : Point := lift (some (23,37)) smooth (by decide +kernel)
def point_26_42 : Point := lift (some (26,42)) smooth (by decide +kernel)
def point_30_19 : Point := lift (some (30,19)) smooth (by decide +kernel)
def point_30_52 : Point := lift (some (30,52)) smooth (by decide +kernel)
def point_31_26 : Point := lift (some (31,26)) smooth (by decide +kernel)
def point_31_45 : Point := lift (some (31,45)) smooth (by decide +kernel)
def point_33_38 : Point := lift (some (33,38)) smooth (by decide +kernel)
def point_36_7 : Point := lift (some (36,7)) smooth (by decide +kernel)
def point_36_64 : Point := lift (some (36,64)) smooth (by decide +kernel)
def point_37_47 : Point := lift (some (37,47)) smooth (by decide +kernel)
def point_39_32 : Point := lift (some (39,32)) smooth (by decide +kernel)
def point_42_22 : Point := lift (some (42,22)) smooth (by decide +kernel)
def point_42_49 : Point := lift (some (42,49)) smooth (by decide +kernel)
def point_43_27 : Point := lift (some (43,27)) smooth (by decide +kernel)
def point_43_44 : Point := lift (some (43,44)) smooth (by decide +kernel)
def point_44_5 : Point := lift (some (44,5)) smooth (by decide +kernel)
def point_46_14 : Point := lift (some (46,14)) smooth (by decide +kernel)
def point_46_57 : Point := lift (some (46,57)) smooth (by decide +kernel)
def point_47_35 : Point := lift (some (47,35)) smooth (by decide +kernel)
def point_47_36 : Point := lift (some (47,36)) smooth (by decide +kernel)
def point_50_63 : Point := lift (some (50,63)) smooth (by decide +kernel)
def point_55_34 : Point := lift (some (55,34)) smooth (by decide +kernel)
def point_55_37 : Point := lift (some (55,37)) smooth (by decide +kernel)
def point_56_18 : Point := lift (some (56,18)) smooth (by decide +kernel)
def point_56_53 : Point := lift (some (56,53)) smooth (by decide +kernel)
def point_58_10 : Point := lift (some (58,10)) smooth (by decide +kernel)
def point_58_61 : Point := lift (some (58,61)) smooth (by decide +kernel)
def point_59_9 : Point := lift (some (59,9)) smooth (by decide +kernel)
def point_59_62 : Point := lift (some (59,62)) smooth (by decide +kernel)
def point_64_34 : Point := lift (some (64,34)) smooth (by decide +kernel)
def point_64_37 : Point := lift (some (64,37)) smooth (by decide +kernel)
def point_66_16 : Point := lift (some (66,16)) smooth (by decide +kernel)
def point_66_55 : Point := lift (some (66,55)) smooth (by decide +kernel)
def point_69_20 : Point := lift (some (69,20)) smooth (by decide +kernel)
def point_69_51 : Point := lift (some (69,51)) smooth (by decide +kernel)
def T : Point := point_4_61
theorem coords_T : coords T=some (4,61) := by decide +kernel
namespace Row1
def sourcePairs : List (ℕ × ℕ) := [(5,11),(5,60),(6,19),(6,35),(6,36),(6,52),(7,14),(7,20),(7,51),(7,57),(8,5),(8,66),(14,22),(14,49),(23,9),(23,62),(24,12),(24,59),(27,20),(27,51),(29,29),(29,42),(30,12),(30,59),(31,3),(31,68),(33,24),(33,47),(35,11),(35,27),(35,44),(35,60),(40,3),(40,68),(41,1),(41,70),(43,25),(43,46),(46,10),(46,61),(49,5),(49,10),(49,61),(49,66),(51,35),(51,36),(54,30),(54,41),(55,21),(55,50),(57,30),(57,31),(57,40),(57,41),(58,31),(58,40),(59,25),(59,26),(59,45),(59,46),(62,13),(62,24),(62,47),(62,58),(63,22),(63,49),(68,18),(68,27),(68,44),(68,53)]
def sourceImages : List Point := [point_18_39,point_18_39,point_9_61,point_3_14,point_3_14,point_9_61,point_26_42,point_66_55,point_66_55,point_26_42,point_47_36,point_47_36,point_55_37,point_55_37,point_59_62,point_59_62,point_50_63,point_50_63,point_31_45,point_31_45,point_42_49,point_42_49,point_64_34,point_64_34,point_19_1,point_19_1,point_46_57,point_46_57,point_20_50,point_0_0,point_0_0,point_20_50,point_10_66,point_10_66,point_18_32,point_18_32,point_1_62,point_1_62,point_39_32,point_39_32,point_3_57,point_1_9,point_1_9,point_3_57,point_69_20,point_69_20,point_31_26,point_31_26,point_30_52,point_30_52,point_17_5,point_22_14,point_22_14,point_17_5,point_43_27,point_43_27,point_20_21,point_30_19,point_30_19,point_20_21,point_36_7,point_10_5,point_10_5,point_36_7,point_11_9,point_11_9,point_23_34,point_69_51,point_69_51,point_23_34,point_4_61,point_4_61]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_69_51

theorem listed_source_points : sourcePairs.all (fun xy => decide (((2:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=72 ∧ 72=71+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 2*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,61),some (4,61)] := by decide +kernel

theorem coords_S : coords S=some (50,8) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (69,51) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(1:F)/(3*(1^2-48)),
    108*2*(1^2+16)/(3*(1^2-48)*1)) := by decide +kernel

theorem source_and_rm : (2:F)^2= -1*(1^2+144)/(1^2+16) ∧ (1:F)^2=3*(1^2-48) := by decide +kernel

theorem ordered_character : (16*((1:F)-4)^2/(1^2+16))^((71-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*71-4*(14):ℤ)=2*16^2 ∧ (14:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![16,17;5,55]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(1:F)⁻¹) • !![-2*1,1-12;2*1+24,2*1]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(16:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (16:F) • rmMatrix ≠ -((16:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((144:ℕ) • T-(4:ℕ) • S)=(32:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=72 := by
  apply exact_order P 72 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 72 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (72+1), ell.val.Prime → ell.val ∣ 72 →
        multiple (72/ell.val) (some (69,51):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((16:ℕ) • P)=9 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 9 ∣ addOrderOf ((16:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (16:ℤ) • Q=(-1:ℤ) • ((144:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (9:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (16:ℤ) • Q=(2*(16:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 9 ∣ addOrderOf ((16:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 16 9 r a hshadow hcleared hmod
end Row1
namespace Row3
def sourcePairs : List (ℕ × ℕ) := [(2,31),(2,40),(5,0),(5,3),(5,68),(6,14),(6,57),(7,4),(7,5),(7,66),(7,67),(8,12),(8,59),(11,19),(11,52),(14,0),(23,19),(23,52),(24,2),(24,5),(24,66),(24,69),(25,8),(25,63),(27,15),(27,56),(30,18),(30,53),(33,8),(33,31),(33,40),(33,63),(35,4),(35,67),(40,6),(40,65),(41,14),(41,57),(43,35),(43,36),(46,17),(46,54),(50,15),(50,56),(51,18),(51,53),(55,31),(55,40),(56,12),(56,59),(57,5),(57,66),(58,20),(58,51),(59,6),(59,65),(60,31),(60,40),(62,5),(62,66),(63,2),(63,9),(63,62),(63,69),(68,1),(68,70),(69,9),(69,10),(69,61),(69,62)]
def sourceImages : List Point := [point_58_10,point_58_10,point_58_61,point_18_39,point_18_39,point_3_14,point_3_14,point_66_55,point_26_42,point_26_42,point_66_55,point_47_36,point_47_36,point_44_5,point_44_5,point_55_37,point_59_62,point_59_62,point_50_63,point_4_10,point_4_10,point_50_63,point_11_62,point_11_62,point_22_57,point_22_57,point_64_34,point_64_34,point_46_57,point_59_9,point_59_9,point_46_57,point_0_0,point_0_0,point_10_66,point_10_66,point_8_67,point_8_67,point_43_44,point_43_44,point_47_35,point_47_35,point_66_16,point_66_16,point_69_20,point_69_20,point_6_46,point_6_46,point_46_14,point_46_14,point_22_14,point_22_14,point_36_64,point_36_64,point_30_19,point_30_19,point_55_34,point_55_34,point_10_5,point_10_5,point_14_39,point_11_9,point_11_9,point_14_39,point_69_51,point_69_51,point_64_37,point_19_70,point_19_70,point_64_37,point_4_61,point_4_61]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_31_45

theorem listed_source_points : sourcePairs.all (fun xy => decide (((8:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=72 ∧ 72=71+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 8*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,61),some (4,61)] := by decide +kernel

theorem coords_S : coords S=some (42,22) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (31,45) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(3:F)/(3*(3^2-48)),
    108*8*(3^2+16)/(3*(3^2-48)*5)) := by decide +kernel

theorem source_and_rm : (8:F)^2= -3*(3^2+144)/(3^2+16) ∧ (5:F)^2=3*(3^2-48) := by decide +kernel

theorem ordered_character : (16*((3:F)-4)^2/(3^2+16))^((71-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*71-4*(124):ℤ)=2*6^2 ∧ (124:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![32,48;53,39]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(5:F)⁻¹) • !![-2*3,3-12;2*3+24,2*3]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(6:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (6:F) • rmMatrix ≠ -((6:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((144:ℕ) • T-(4:ℕ) • S)=(12:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=72 := by
  apply exact_order P 72 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 72 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (72+1), ell.val.Prime → ell.val ∣ 72 →
        multiple (72/ell.val) (some (31,45):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((6:ℕ) • P)=12 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 3 ∣ addOrderOf ((6:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (6:ℤ) • Q=(1:ℤ) • ((144:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (6:ℤ) • Q=(2*(6:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((6:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 6 3 r a hshadow hcleared hmod
end Row3
namespace Row5
def sourcePairs : List (ℕ × ℕ) := [(2,22),(2,49),(5,11),(5,60),(6,16),(6,55),(7,21),(7,33),(7,38),(7,50),(8,8),(8,63),(11,20),(11,51),(14,3),(14,68),(23,33),(23,38),(25,32),(25,35),(25,36),(25,39),(29,13),(29,58),(30,32),(30,39),(31,16),(31,24),(31,47),(31,55),(40,9),(40,62),(41,31),(41,35),(41,36),(41,40),(49,23),(49,48),(50,9),(50,21),(50,50),(50,62),(51,24),(51,47),(54,29),(54,31),(54,40),(54,42),(55,16),(55,34),(55,37),(55,55),(57,13),(57,26),(57,45),(57,58),(58,16),(58,25),(58,46),(58,55),(59,22),(59,49),(62,5),(62,19),(62,52),(62,66),(63,1),(63,70),(69,3),(69,68)]
def sourceImages : List Point := [point_58_10,point_58_10,point_58_61,point_58_61,point_3_14,point_3_14,point_66_55,point_26_42,point_26_42,point_66_55,point_56_53,point_56_53,point_44_5,point_44_5,point_14_32,point_14_32,point_23_37,point_23_37,point_11_62,point_17_66,point_17_66,point_11_62,point_42_49,point_42_49,point_6_25,point_6_25,point_37_47,point_19_1,point_19_1,point_37_47,point_10_66,point_10_66,point_8_67,point_18_32,point_18_32,point_8_67,point_1_9,point_1_9,point_33_38,point_66_16,point_66_16,point_33_38,point_56_18,point_56_18,point_31_26,point_42_22,point_42_22,point_31_26,point_30_52,point_6_46,point_6_46,point_30_52,point_22_14,point_17_5,point_17_5,point_22_14,point_43_27,point_36_64,point_36_64,point_43_27,point_30_19,point_30_19,point_36_7,point_10_5,point_10_5,point_36_7,point_11_9,point_11_9,point_19_70,point_19_70,point_4_61,point_4_61]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_66_55

theorem listed_source_points : sourcePairs.all (fun xy => decide (((18:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=72 ∧ 72=71+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 18*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,61),some (4,61)] := by decide +kernel

theorem coords_S : coords S=some (18,32) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (66,55) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(5:F)/(3*(5^2-48)),
    108*18*(5^2+16)/(3*(5^2-48)*12)) := by decide +kernel

theorem source_and_rm : (18:F)^2= -5*(5^2+144)/(5^2+16) ∧ (12:F)^2=3*(5^2-48) := by decide +kernel

theorem ordered_character : (16*((5:F)-4)^2/(5^2+16))^((71-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*71-4*(134):ℤ)=2*4^2 ∧ (134:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![49,13;18,22]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(12:F)⁻¹) • !![-2*5,5-12;2*5+24,2*5]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(4:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (4:F) • rmMatrix ≠ -((4:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((144:ℕ) • T-(4:ℕ) • S)=(8:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=24 := by
  apply exact_order P 24 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 24 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (24+1), ell.val.Prime → ell.val ∣ 24 →
        multiple (24/ell.val) (some (66,55):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((4:ℕ) • P)=6 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 3 ∣ addOrderOf ((4:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (4:ℤ) • Q=(-1:ℤ) • ((144:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (4:ℤ) • Q=(2*(4:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 4 3 r a hshadow hcleared hmod
end Row5
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P71
