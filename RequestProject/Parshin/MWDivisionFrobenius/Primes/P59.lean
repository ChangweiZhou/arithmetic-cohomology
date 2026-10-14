import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P59
open Finite
local instance : Fact (Nat.Prime 59) := ⟨by decide +kernel⟩
abbrev F := ZMod 59
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_2_12 : Point := lift (some (2,12)) smooth (by decide +kernel)
def point_2_47 : Point := lift (some (2,47)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_49 : Point := lift (some (4,49)) smooth (by decide +kernel)
def point_8_17 : Point := lift (some (8,17)) smooth (by decide +kernel)
def point_10_21 : Point := lift (some (10,21)) smooth (by decide +kernel)
def point_10_38 : Point := lift (some (10,38)) smooth (by decide +kernel)
def point_12_40 : Point := lift (some (12,40)) smooth (by decide +kernel)
def point_15_18 : Point := lift (some (15,18)) smooth (by decide +kernel)
def point_15_41 : Point := lift (some (15,41)) smooth (by decide +kernel)
def point_16_13 : Point := lift (some (16,13)) smooth (by decide +kernel)
def point_16_46 : Point := lift (some (16,46)) smooth (by decide +kernel)
def point_17_13 : Point := lift (some (17,13)) smooth (by decide +kernel)
def point_18_25 : Point := lift (some (18,25)) smooth (by decide +kernel)
def point_18_34 : Point := lift (some (18,34)) smooth (by decide +kernel)
def point_19_3 : Point := lift (some (19,3)) smooth (by decide +kernel)
def point_19_56 : Point := lift (some (19,56)) smooth (by decide +kernel)
def point_22_7 : Point := lift (some (22,7)) smooth (by decide +kernel)
def point_22_52 : Point := lift (some (22,52)) smooth (by decide +kernel)
def point_24_23 : Point := lift (some (24,23)) smooth (by decide +kernel)
def point_26_13 : Point := lift (some (26,13)) smooth (by decide +kernel)
def point_26_46 : Point := lift (some (26,46)) smooth (by decide +kernel)
def point_28_16 : Point := lift (some (28,16)) smooth (by decide +kernel)
def point_28_43 : Point := lift (some (28,43)) smooth (by decide +kernel)
def point_30_22 : Point := lift (some (30,22)) smooth (by decide +kernel)
def point_30_37 : Point := lift (some (30,37)) smooth (by decide +kernel)
def point_32_4 : Point := lift (some (32,4)) smooth (by decide +kernel)
def point_32_55 : Point := lift (some (32,55)) smooth (by decide +kernel)
def point_34_27 : Point := lift (some (34,27)) smooth (by decide +kernel)
def point_36_55 : Point := lift (some (36,55)) smooth (by decide +kernel)
def point_38_7 : Point := lift (some (38,7)) smooth (by decide +kernel)
def point_38_52 : Point := lift (some (38,52)) smooth (by decide +kernel)
def point_39_32 : Point := lift (some (39,32)) smooth (by decide +kernel)
def point_45_27 : Point := lift (some (45,27)) smooth (by decide +kernel)
def point_45_32 : Point := lift (some (45,32)) smooth (by decide +kernel)
def point_46_20 : Point := lift (some (46,20)) smooth (by decide +kernel)
def point_46_39 : Point := lift (some (46,39)) smooth (by decide +kernel)
def point_48_24 : Point := lift (some (48,24)) smooth (by decide +kernel)
def point_48_35 : Point := lift (some (48,35)) smooth (by decide +kernel)
def point_50_4 : Point := lift (some (50,4)) smooth (by decide +kernel)
def point_50_55 : Point := lift (some (50,55)) smooth (by decide +kernel)
def point_52_19 : Point := lift (some (52,19)) smooth (by decide +kernel)
def point_52_40 : Point := lift (some (52,40)) smooth (by decide +kernel)
def point_53_5 : Point := lift (some (53,5)) smooth (by decide +kernel)
def point_53_54 : Point := lift (some (53,54)) smooth (by decide +kernel)
def point_54_19 : Point := lift (some (54,19)) smooth (by decide +kernel)
def point_54_40 : Point := lift (some (54,40)) smooth (by decide +kernel)
def point_56_8 : Point := lift (some (56,8)) smooth (by decide +kernel)
def point_56_51 : Point := lift (some (56,51)) smooth (by decide +kernel)
def point_58_7 : Point := lift (some (58,7)) smooth (by decide +kernel)
def point_58_52 : Point := lift (some (58,52)) smooth (by decide +kernel)
def T : Point := point_4_49
theorem coords_T : coords T=some (4,49) := by decide +kernel
namespace Row7
def sourcePairs : List (ℕ × ℕ) := [(10,18),(10,41),(12,8),(12,14),(12,45),(12,51),(15,20),(15,39),(17,10),(17,49),(22,4),(22,21),(22,38),(22,55),(25,18),(25,27),(25,32),(25,41),(26,29),(26,30),(27,7),(27,8),(27,51),(27,52),(29,20),(29,22),(29,37),(29,39),(30,8),(30,51),(32,12),(32,47),(34,17),(34,29),(34,30),(34,42),(35,23),(35,36),(36,6),(36,53),(39,4),(39,11),(39,48),(39,55),(42,21),(42,38),(50,24),(50,35),(53,3),(53,56),(56,6),(56,28),(56,31),(56,53),(57,8),(57,51),(58,12),(58,47)]
def sourceImages : List Point := [point_50_55,point_50_55,point_22_7,point_15_18,point_15_18,point_22_7,point_8_17,point_8_17,point_10_38,point_10_38,point_24_23,point_18_25,point_18_25,point_24_23,point_54_40,point_58_7,point_58_7,point_54_40,point_26_13,point_26_13,point_34_27,point_56_8,point_56_8,point_34_27,point_0_0,point_17_13,point_17_13,point_0_0,point_19_3,point_19_3,point_38_52,point_38_52,point_58_52,point_18_34,point_18_34,point_58_52,point_30_37,point_30_37,point_45_32,point_45_32,point_45_27,point_22_52,point_22_52,point_45_27,point_38_7,point_38_7,point_2_47,point_2_47,point_52_40,point_52_40,point_50_4,point_30_22,point_30_22,point_50_4,point_32_4,point_32_4,point_48_24,point_48_24,point_4_49,point_4_49]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_18_25

theorem listed_source_points : sourcePairs.all (fun xy => decide (((1:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=60 ∧ 60=59+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 1*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,49),some (4,49)] := by decide +kernel

theorem coords_S : coords S=some (45,32) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (18,25) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(7:F)/(3*(7^2-48)),
    108*1*(7^2+16)/(3*(7^2-48)*11)) := by decide +kernel

theorem source_and_rm : (1:F)^2= -7*(7^2+144)/(7^2+16) ∧ (11:F)^2=3*(7^2-48) := by decide +kernel

theorem ordered_character : (16*((7:F)-4)^2/(7^2+16))^((59-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*59-4*(110):ℤ)=2*4^2 ∧ (110:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![35,42;23,24]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(11:F)⁻¹) • !![-2*7,7-12;2*7+24,2*7]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-4:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-4:F) • rmMatrix ≠ -((-4:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((120:ℕ) • T-(4:ℕ) • S)=(8:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=60 := by
  apply exact_order P 60 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 60 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (60+1), ell.val.Prime → ell.val ∣ 60 →
        multiple (60/ell.val) (some (18,25):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((4:ℕ) • P)=15 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 15 ∣ addOrderOf ((4:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (4:ℤ) • Q=(1:ℤ) • ((120:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (15:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (4:ℤ) • Q=(2*(4:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 15 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 4 15 r a hshadow hcleared hmod
end Row7
namespace Row13
def sourcePairs : List (ℕ × ℕ) := [(3,25),(3,27),(3,32),(3,34),(8,16),(8,43),(10,25),(10,34),(12,1),(12,20),(12,39),(12,58),(13,15),(13,23),(13,36),(13,44),(15,17),(15,42),(17,24),(17,35),(25,27),(25,32),(26,23),(26,25),(26,34),(26,36),(27,17),(27,42),(28,25),(28,34),(29,23),(29,36),(30,14),(30,45),(32,7),(32,52),(35,7),(35,52),(36,10),(36,49),(39,20),(39,39),(43,16),(43,43),(46,15),(46,44),(50,18),(50,41),(54,5),(54,54),(56,13),(56,46),(57,17),(57,42),(58,11),(58,23),(58,36),(58,48)]
def sourceImages : List Point := [point_54_19,point_2_12,point_2_12,point_54_19,point_4_10,point_4_10,point_10_21,point_10_21,point_15_18,point_22_7,point_22_7,point_15_18,point_46_20,point_12_40,point_12_40,point_46_20,point_8_17,point_8_17,point_10_38,point_10_38,point_54_40,point_54_40,point_15_41,point_26_13,point_26_13,point_15_41,point_56_8,point_56_8,point_46_39,point_46_39,point_17_13,point_17_13,point_19_3,point_19_3,point_32_55,point_32_55,point_52_19,point_52_19,point_45_32,point_45_32,point_45_27,point_45_27,point_36_55,point_36_55,point_16_13,point_16_13,point_2_47,point_2_47,point_26_46,point_26_46,point_30_22,point_30_22,point_39_32,point_39_32,point_16_46,point_48_24,point_48_24,point_16_46,point_4_49,point_4_49]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_28_43

theorem listed_source_points : sourcePairs.all (fun xy => decide (((29:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=60 ∧ 60=59+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 29*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,49),some (4,49)] := by decide +kernel

theorem coords_S : coords S=some (28,16) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (28,43) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(13:F)/(3*(13^2-48)),
    108*29*(13^2+16)/(3*(13^2-48)*3)) := by decide +kernel

theorem source_and_rm : (29:F)^2= -13*(13^2+144)/(13^2+16) ∧ (3:F)^2=3*(13^2-48) := by decide +kernel

theorem ordered_character : (16*((13:F)-4)^2/(13^2+16))^((59-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*59-4*(116):ℤ)=2*2^2 ∧ (116:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![11,20;56,48]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(3:F)⁻¹) • !![-2*13,13-12;2*13+24,2*13]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-2:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-2:F) • rmMatrix ≠ -((-2:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((120:ℕ) • T-(4:ℕ) • S)=(4:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=15 := by
  apply exact_order P 15 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 15 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (15+1), ell.val.Prime → ell.val ∣ 15 →
        multiple (15/ell.val) (some (28,43):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((2:ℕ) • P)=15 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 15 ∣ addOrderOf ((2:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (2:ℤ) • Q=(1:ℤ) • ((120:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (15:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2:ℤ) • Q=(2*(2:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 15 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 2 15 r a hshadow hcleared hmod
end Row13
namespace Row17
def sourcePairs : List (ℕ × ℕ) := [(3,9),(3,50),(8,4),(8,8),(8,51),(8,55),(12,17),(12,42),(22,23),(22,24),(22,35),(22,36),(25,11),(25,48),(26,1),(26,58),(28,22),(28,37),(30,19),(30,23),(30,36),(30,40),(31,1),(31,58),(32,6),(32,15),(32,44),(32,53),(34,22),(34,37),(35,16),(35,25),(35,34),(35,43),(36,11),(36,48),(39,10),(39,49),(42,14),(42,45),(43,12),(43,47),(46,10),(46,49),(50,3),(50,14),(50,45),(50,56),(54,10),(54,26),(54,33),(54,49),(56,8),(56,51),(58,9),(58,26),(58,33),(58,50)]
def sourceImages : List Point := [point_54_19,point_54_19,point_28_43,point_4_10,point_4_10,point_28_43,point_22_7,point_22_7,point_18_25,point_24_23,point_24_23,point_18_25,point_58_7,point_58_7,point_26_13,point_26_13,point_46_39,point_46_39,point_19_3,point_53_54,point_53_54,point_19_3,point_53_5,point_53_5,point_38_52,point_32_55,point_32_55,point_38_52,point_58_52,point_58_52,point_30_37,point_52_19,point_52_19,point_30_37,point_45_32,point_45_32,point_22_52,point_22_52,point_38_7,point_38_7,point_48_35,point_48_35,point_28_16,point_28_16,point_2_47,point_56_51,point_56_51,point_2_47,point_19_56,point_26_46,point_26_46,point_19_56,point_30_22,point_30_22,point_48_24,point_16_46,point_16_46,point_48_24,point_4_49,point_4_49]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_2_47

theorem listed_source_points : sourcePairs.all (fun xy => decide (((5:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=60 ∧ 60=59+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 5*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,49),some (4,49)] := by decide +kernel

theorem coords_S : coords S=some (22,52) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (2,47) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(17:F)/(3*(17^2-48)),
    108*5*(17^2+16)/(3*(17^2-48)*29)) := by decide +kernel

theorem source_and_rm : (5:F)^2= -17*(17^2+144)/(17^2+16) ∧ (29:F)^2=3*(17^2-48) := by decide +kernel

theorem ordered_character : (16*((17:F)-4)^2/(17^2+16))^((59-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*59-4*(46):ℤ)=2*12^2 ∧ (46:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![54,58;12,5]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(29:F)⁻¹) • !![-2*17,17-12;2*17+24,2*17]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-12:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-12:F) • rmMatrix ≠ -((-12:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((120:ℕ) • T-(4:ℕ) • S)=(24:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=60 := by
  apply exact_order P 60 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 60 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (60+1), ell.val.Prime → ell.val ∣ 60 →
        multiple (60/ell.val) (some (2,47):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((12:ℕ) • P)=5 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 5 ∣ addOrderOf ((12:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (12:ℤ) • Q=(1:ℤ) • ((120:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (12:ℤ) • Q=(2*(12:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((12:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 12 5 r a hshadow hcleared hmod
end Row17
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P59
