import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P47
open Finite
local instance : Fact (Nat.Prime 47) := ⟨by decide +kernel⟩
abbrev F := ZMod 47
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_3_17 : Point := lift (some (3,17)) smooth (by decide +kernel)
def point_3_30 : Point := lift (some (3,30)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_37 : Point := lift (some (4,37)) smooth (by decide +kernel)
def point_10_3 : Point := lift (some (10,3)) smooth (by decide +kernel)
def point_10_44 : Point := lift (some (10,44)) smooth (by decide +kernel)
def point_12_35 : Point := lift (some (12,35)) smooth (by decide +kernel)
def point_14_12 : Point := lift (some (14,12)) smooth (by decide +kernel)
def point_14_35 : Point := lift (some (14,35)) smooth (by decide +kernel)
def point_15_19 : Point := lift (some (15,19)) smooth (by decide +kernel)
def point_15_28 : Point := lift (some (15,28)) smooth (by decide +kernel)
def point_17_15 : Point := lift (some (17,15)) smooth (by decide +kernel)
def point_17_32 : Point := lift (some (17,32)) smooth (by decide +kernel)
def point_18_5 : Point := lift (some (18,5)) smooth (by decide +kernel)
def point_18_42 : Point := lift (some (18,42)) smooth (by decide +kernel)
def point_19_11 : Point := lift (some (19,11)) smooth (by decide +kernel)
def point_19_36 : Point := lift (some (19,36)) smooth (by decide +kernel)
def point_20_7 : Point := lift (some (20,7)) smooth (by decide +kernel)
def point_20_40 : Point := lift (some (20,40)) smooth (by decide +kernel)
def point_21_12 : Point := lift (some (21,12)) smooth (by decide +kernel)
def point_21_35 : Point := lift (some (21,35)) smooth (by decide +kernel)
def point_22_6 : Point := lift (some (22,6)) smooth (by decide +kernel)
def point_22_41 : Point := lift (some (22,41)) smooth (by decide +kernel)
def point_24_9 : Point := lift (some (24,9)) smooth (by decide +kernel)
def point_24_38 : Point := lift (some (24,38)) smooth (by decide +kernel)
def point_31_32 : Point := lift (some (31,32)) smooth (by decide +kernel)
def point_34_6 : Point := lift (some (34,6)) smooth (by decide +kernel)
def point_34_41 : Point := lift (some (34,41)) smooth (by decide +kernel)
def point_36_11 : Point := lift (some (36,11)) smooth (by decide +kernel)
def point_36_36 : Point := lift (some (36,36)) smooth (by decide +kernel)
def point_38_6 : Point := lift (some (38,6)) smooth (by decide +kernel)
def point_38_41 : Point := lift (some (38,41)) smooth (by decide +kernel)
def point_39_11 : Point := lift (some (39,11)) smooth (by decide +kernel)
def point_39_36 : Point := lift (some (39,36)) smooth (by decide +kernel)
def point_40_8 : Point := lift (some (40,8)) smooth (by decide +kernel)
def point_40_39 : Point := lift (some (40,39)) smooth (by decide +kernel)
def point_41_23 : Point := lift (some (41,23)) smooth (by decide +kernel)
def point_41_24 : Point := lift (some (41,24)) smooth (by decide +kernel)
def point_42_21 : Point := lift (some (42,21)) smooth (by decide +kernel)
def point_45_31 : Point := lift (some (45,31)) smooth (by decide +kernel)
def point_46_15 : Point := lift (some (46,15)) smooth (by decide +kernel)
def point_46_32 : Point := lift (some (46,32)) smooth (by decide +kernel)
def T : Point := point_4_37
theorem coords_T : coords T=some (4,37) := by decide +kernel
namespace Row7
def sourcePairs : List (ℕ × ℕ) := [(3,3),(3,44),(6,1),(6,46),(8,14),(8,22),(8,25),(8,33),(10,15),(10,22),(10,25),(10,32),(14,0),(22,3),(22,13),(22,34),(22,44),(23,0),(23,13),(23,34),(24,1),(24,21),(24,26),(24,46),(26,7),(26,40),(27,20),(27,27),(30,10),(30,37),(36,8),(36,39),(40,7),(40,22),(40,25),(40,40),(41,7),(41,40),(42,7),(42,40),(44,22),(44,25),(45,9),(45,38),(46,23),(46,24)]
def sourceImages : List Point := [point_46_15,point_46_15,point_39_11,point_39_11,point_41_23,point_38_41,point_38_41,point_41_23,point_36_36,point_24_38,point_24_38,point_36_36,point_15_19,point_3_30,point_17_32,point_17_32,point_3_30,point_14_35,point_0_0,point_0_0,point_21_12,point_36_11,point_36_11,point_21_12,point_15_28,point_15_28,point_38_6,point_38_6,point_14_12,point_14_12,point_40_8,point_40_8,point_18_42,point_12_35,point_12_35,point_18_42,point_19_36,point_19_36,point_21_35,point_21_35,point_22_6,point_22_6,point_17_15,point_17_15,point_34_6,point_34_6,point_4_37,point_4_37]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_40_39

theorem listed_source_points : sourcePairs.all (fun xy => decide (((19:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=48 ∧ 48=47+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 19*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,37),some (4,37)] := by decide +kernel

theorem coords_S : coords S=some (45,16) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (40,39) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(7:F)/(3*(7^2-48)),
    108*19*(7^2+16)/(3*(7^2-48)*12)) := by decide +kernel

theorem source_and_rm : (19:F)^2= -7*(7^2+144)/(7^2+16) ∧ (12:F)^2=3*(7^2-48) := by decide +kernel

theorem ordered_character : (16*((7:F)-4)^2/(7^2+16))^((47-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*47-4*(44):ℤ)=2*10^2 ∧ (44:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![45,6;39,2]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(12:F)⁻¹) • !![-2*7,7-12;2*7+24,2*7]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(10:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (10:F) • rmMatrix ≠ -((10:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((96:ℕ) • T-(4:ℕ) • S)=(20:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=48 := by
  apply exact_order P 48 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 48 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (48+1), ell.val.Prime → ell.val ∣ 48 →
        multiple (48/ell.val) (some (40,39):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((10:ℕ) • P)=24 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 3 ∣ addOrderOf ((10:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (10:ℤ) • Q=(1:ℤ) • ((96:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (10:ℤ) • Q=(2*(10:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((10:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 10 3 r a hshadow hcleared hmod
end Row7
namespace Row12
def sourcePairs : List (ℕ × ℕ) := [(9,13),(9,34),(10,13),(10,34),(11,9),(11,17),(11,30),(11,38),(14,5),(14,42),(22,11),(22,14),(22,33),(22,36),(23,23),(23,24),(24,8),(24,9),(24,38),(24,39),(25,10),(25,37),(26,19),(26,28),(27,18),(27,29),(36,23),(36,24),(37,19),(37,28),(40,5),(40,42),(41,1),(41,46),(42,20),(42,27),(44,23),(44,24),(45,8),(45,22),(45,25),(45,39),(46,11),(46,23),(46,24),(46,36)]
def sourceImages : List Point := [point_3_17,point_3_17,point_36_36,point_36_36,point_20_7,point_10_3,point_10_3,point_20_7,point_15_19,point_15_19,point_17_32,point_3_30,point_3_30,point_17_32,point_0_0,point_0_0,point_21_12,point_36_11,point_36_11,point_21_12,point_4_10,point_4_10,point_40_39,point_40_39,point_38_6,point_38_6,point_31_32,point_31_32,point_34_41,point_34_41,point_12_35,point_12_35,point_41_24,point_41_24,point_24_9,point_24_9,point_22_6,point_22_6,point_17_15,point_42_21,point_42_21,point_17_15,point_34_6,point_18_5,point_18_5,point_34_6,point_4_37,point_4_37]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_41_24

theorem listed_source_points : sourcePairs.all (fun xy => decide (((4:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=48 ∧ 48=47+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 4*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,37),some (4,37)] := by decide +kernel

theorem coords_S : coords S=some (14,35) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (41,24) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(12:F)/(3*(12^2-48)),
    108*4*(12^2+16)/(3*(12^2-48)*10)) := by decide +kernel

theorem source_and_rm : (4:F)^2= -12*(12^2+144)/(12^2+16) ∧ (10:F)^2=3*(12^2-48) := by decide +kernel

theorem ordered_character : (16*((12:F)-4)^2/(12^2+16))^((47-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*47-4*(-34):ℤ)=2*16^2 ∧ (-34:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![38,0;18,9]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(10:F)⁻¹) • !![-2*12,12-12;2*12+24,2*12]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(16:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (16:F) • rmMatrix ≠ -((16:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((96:ℕ) • T-(4:ℕ) • S)=(32:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=48 := by
  apply exact_order P 48 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 48 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (48+1), ell.val.Prime → ell.val ∣ 48 →
        multiple (48/ell.val) (some (41,24):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((16:ℕ) • P)=3 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 3 ∣ addOrderOf ((16:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (16:ℤ) • Q=(-1:ℤ) • ((96:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (16:ℤ) • Q=(2*(16:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((16:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 16 3 r a hshadow hcleared hmod
end Row12
namespace Row13
def sourcePairs : List (ℕ × ℕ) := [(3,14),(3,33),(6,15),(6,32),(8,11),(8,16),(8,31),(8,36),(10,18),(10,21),(10,26),(10,29),(12,17),(12,21),(12,26),(12,30),(23,6),(23,14),(23,33),(23,41),(25,13),(25,34),(26,3),(26,10),(26,37),(26,44),(27,10),(27,37),(29,4),(29,8),(29,39),(29,43),(37,18),(37,29),(40,19),(40,28),(41,2),(41,17),(41,30),(41,45),(44,22),(44,25),(45,4),(45,43),(46,13),(46,34)]
def sourceImages : List Point := [point_46_15,point_46_15,point_20_40,point_20_40,point_38_41,point_41_23,point_41_23,point_38_41,point_24_38,point_36_36,point_36_36,point_24_38,point_39_36,point_10_44,point_10_44,point_39_36,point_0_0,point_14_35,point_14_35,point_0_0,point_4_10,point_4_10,point_15_28,point_40_39,point_40_39,point_15_28,point_19_11,point_19_11,point_22_41,point_45_31,point_45_31,point_22_41,point_34_41,point_34_41,point_12_35,point_12_35,point_19_36,point_41_24,point_41_24,point_19_36,point_46_32,point_46_32,point_42_21,point_42_21,point_34_6,point_34_6,point_4_37,point_4_37]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_3_30

theorem listed_source_points : sourcePairs.all (fun xy => decide (((3:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=48 ∧ 48=47+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 3*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,37),some (4,37)] := by decide +kernel

theorem coords_S : coords S=some (3,17) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (3,30) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(13:F)/(3*(13^2-48)),
    108*3*(13^2+16)/(3*(13^2-48)*9)) := by decide +kernel

theorem source_and_rm : (3:F)^2= -13*(13^2+144)/(13^2+16) ∧ (9:F)^2=3*(13^2-48) := by decide +kernel

theorem ordered_character : (16*((13:F)-4)^2/(13^2+16))^((47-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*47-4*(-68):ℤ)=2*18^2 ∧ (-68:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![21,1;3,26]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(9:F)⁻¹) • !![-2*13,13-12;2*13+24,2*13]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-18:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-18:F) • rmMatrix ≠ -((-18:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((96:ℕ) • T-(4:ℕ) • S)=(36:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=4 := by
  apply exact_order P 4 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 4 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (4+1), ell.val.Prime → ell.val ∣ 4 →
        multiple (4/ell.val) (some (3,30):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((18:ℕ) • P)=2 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((18:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (18:ℤ) • Q=(1:ℤ) • ((96:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (18:ℤ) • Q=(2*(18:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((18:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 18 1 r a hshadow hcleared hmod
end Row13
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P47
