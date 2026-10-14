import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P67
open Finite
local instance : Fact (Nat.Prime 67) := ⟨by decide +kernel⟩
abbrev F := ZMod 67
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_1_12 : Point := lift (some (1,12)) smooth (by decide +kernel)
def point_1_55 : Point := lift (some (1,55)) smooth (by decide +kernel)
def point_2_19 : Point := lift (some (2,19)) smooth (by decide +kernel)
def point_2_48 : Point := lift (some (2,48)) smooth (by decide +kernel)
def point_3_11 : Point := lift (some (3,11)) smooth (by decide +kernel)
def point_3_56 : Point := lift (some (3,56)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_57 : Point := lift (some (4,57)) smooth (by decide +kernel)
def point_5_6 : Point := lift (some (5,6)) smooth (by decide +kernel)
def point_7_2 : Point := lift (some (7,2)) smooth (by decide +kernel)
def point_7_65 : Point := lift (some (7,65)) smooth (by decide +kernel)
def point_9_26 : Point := lift (some (9,26)) smooth (by decide +kernel)
def point_9_41 : Point := lift (some (9,41)) smooth (by decide +kernel)
def point_11_31 : Point := lift (some (11,31)) smooth (by decide +kernel)
def point_11_36 : Point := lift (some (11,36)) smooth (by decide +kernel)
def point_13_6 : Point := lift (some (13,6)) smooth (by decide +kernel)
def point_13_61 : Point := lift (some (13,61)) smooth (by decide +kernel)
def point_14_18 : Point := lift (some (14,18)) smooth (by decide +kernel)
def point_14_49 : Point := lift (some (14,49)) smooth (by decide +kernel)
def point_15_19 : Point := lift (some (15,19)) smooth (by decide +kernel)
def point_15_48 : Point := lift (some (15,48)) smooth (by decide +kernel)
def point_16_32 : Point := lift (some (16,32)) smooth (by decide +kernel)
def point_19_14 : Point := lift (some (19,14)) smooth (by decide +kernel)
def point_19_53 : Point := lift (some (19,53)) smooth (by decide +kernel)
def point_20_26 : Point := lift (some (20,26)) smooth (by decide +kernel)
def point_22_27 : Point := lift (some (22,27)) smooth (by decide +kernel)
def point_22_40 : Point := lift (some (22,40)) smooth (by decide +kernel)
def point_24_29 : Point := lift (some (24,29)) smooth (by decide +kernel)
def point_24_38 : Point := lift (some (24,38)) smooth (by decide +kernel)
def point_26_16 : Point := lift (some (26,16)) smooth (by decide +kernel)
def point_26_51 : Point := lift (some (26,51)) smooth (by decide +kernel)
def point_30_1 : Point := lift (some (30,1)) smooth (by decide +kernel)
def point_30_66 : Point := lift (some (30,66)) smooth (by decide +kernel)
def point_31_11 : Point := lift (some (31,11)) smooth (by decide +kernel)
def point_31_56 : Point := lift (some (31,56)) smooth (by decide +kernel)
def point_32_5 : Point := lift (some (32,5)) smooth (by decide +kernel)
def point_32_62 : Point := lift (some (32,62)) smooth (by decide +kernel)
def point_33_11 : Point := lift (some (33,11)) smooth (by decide +kernel)
def point_33_56 : Point := lift (some (33,56)) smooth (by decide +kernel)
def point_38_26 : Point := lift (some (38,26)) smooth (by decide +kernel)
def point_38_41 : Point := lift (some (38,41)) smooth (by decide +kernel)
def point_39_24 : Point := lift (some (39,24)) smooth (by decide +kernel)
def point_40_24 : Point := lift (some (40,24)) smooth (by decide +kernel)
def point_40_43 : Point := lift (some (40,43)) smooth (by decide +kernel)
def point_42_30 : Point := lift (some (42,30)) smooth (by decide +kernel)
def point_42_37 : Point := lift (some (42,37)) smooth (by decide +kernel)
def point_44_50 : Point := lift (some (44,50)) smooth (by decide +kernel)
def point_46_8 : Point := lift (some (46,8)) smooth (by decide +kernel)
def point_46_59 : Point := lift (some (46,59)) smooth (by decide +kernel)
def point_49_6 : Point := lift (some (49,6)) smooth (by decide +kernel)
def point_49_61 : Point := lift (some (49,61)) smooth (by decide +kernel)
def point_50_19 : Point := lift (some (50,19)) smooth (by decide +kernel)
def point_50_48 : Point := lift (some (50,48)) smooth (by decide +kernel)
def point_55_24 : Point := lift (some (55,24)) smooth (by decide +kernel)
def point_55_43 : Point := lift (some (55,43)) smooth (by decide +kernel)
def point_57_7 : Point := lift (some (57,7)) smooth (by decide +kernel)
def point_57_60 : Point := lift (some (57,60)) smooth (by decide +kernel)
def point_59_32 : Point := lift (some (59,32)) smooth (by decide +kernel)
def point_61_20 : Point := lift (some (61,20)) smooth (by decide +kernel)
def point_61_47 : Point := lift (some (61,47)) smooth (by decide +kernel)
def T : Point := point_4_57
theorem coords_T : coords T=some (4,57) := by decide +kernel
namespace Row1
def sourcePairs : List (ℕ × ℕ) := [(1,16),(1,51),(3,13),(3,33),(3,34),(3,54),(5,3),(5,10),(5,57),(5,64),(6,11),(6,56),(7,2),(7,65),(12,10),(12,57),(15,4),(15,63),(17,3),(17,24),(17,43),(17,64),(20,33),(20,34),(25,5),(25,62),(27,29),(27,30),(27,37),(27,38),(28,31),(28,36),(33,29),(33,38),(36,7),(36,21),(36,46),(36,60),(37,9),(37,58),(39,12),(39,55),(41,22),(41,45),(42,24),(42,43),(45,28),(45,39),(50,0),(56,14),(56,23),(56,44),(56,53),(58,11),(58,56),(62,20),(62,47),(63,5),(63,14),(63,53),(63,62),(64,0),(64,22),(64,45),(66,32),(66,35)]
def sourceImages : List Point := [point_20_26,point_20_26,point_61_20,point_3_11,point_3_11,point_61_20,point_42_30,point_30_66,point_30_66,point_42_30,point_5_6,point_5_6,point_50_48,point_50_48,point_50_19,point_50_19,point_39_24,point_39_24,point_1_55,point_19_53,point_19_53,point_1_55,point_26_16,point_26_16,point_1_12,point_1_12,point_7_2,point_11_36,point_11_36,point_7_2,point_55_24,point_55_24,point_0_0,point_0_0,point_4_10,point_9_41,point_9_41,point_4_10,point_38_26,point_38_26,point_9_26,point_9_26,point_13_61,point_13_61,point_22_27,point_22_27,point_22_40,point_22_40,point_49_61,point_15_19,point_16_32,point_16_32,point_15_19,point_26_51,point_26_51,point_13_6,point_13_6,point_42_37,point_57_60,point_57_60,point_42_37,point_31_11,point_57_7,point_57_7,point_11_31,point_11_31,point_4_57,point_4_57]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_11_36

theorem listed_source_points : sourcePairs.all (fun xy => decide (((31:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=68 ∧ 68=67+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 31*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,57),some (4,57)] := by decide +kernel

theorem coords_S : coords S=some (11,31) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (11,36) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(1:F)/(3*(1^2-48)),
    108*31*(1^2+16)/(3*(1^2-48)*23)) := by decide +kernel

theorem source_and_rm : (31:F)^2= -1*(1^2+144)/(1^2+16) ∧ (23:F)^2=3*(1^2-48) := by decide +kernel

theorem ordered_character : (16*((1:F)-4)^2/(1^2+16))^((67-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*67-4*(132):ℤ)=2*2^2 ∧ (132:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![3,50;28,64]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(23:F)⁻¹) • !![-2*1,1-12;2*1+24,2*1]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(2:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (2:F) • rmMatrix ≠ -((2:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((136:ℕ) • T-(4:ℕ) • S)=(4:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=68 := by
  apply exact_order P 68 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 68 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (68+1), ell.val.Prime → ell.val ∣ 68 →
        multiple (68/ell.val) (some (11,36):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((2:ℕ) • P)=34 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 17 ∣ addOrderOf ((2:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (2:ℤ) • Q=(1:ℤ) • ((136:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (17:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2:ℤ) • Q=(2*(2:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 17 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 2 17 r a hshadow hcleared hmod
def directSourcePairs : List (ℕ × ℕ) := (List.range 67).flatMap fun (x : ℕ) =>
  ((List.range 67).filter (fun (y : ℕ) => ((31:F)*x-(y:F)^2)^2=((x:F)^2+2)*((x:F)^2-8*x-2))).map (fun y => (x,y))
theorem independent_plane_census : directSourcePairs=sourcePairs := by decide +kernel
end Row1
namespace Row3
def sourcePairs : List (ℕ × ℕ) := [(1,11),(1,13),(1,54),(1,56),(3,15),(3,52),(5,0),(6,1),(6,8),(6,59),(6,66),(7,20),(7,25),(7,42),(7,47),(14,14),(14,53),(17,2),(17,13),(17,54),(17,65),(18,31),(18,36),(20,32),(20,35),(27,5),(27,10),(27,57),(27,62),(28,9),(28,58),(29,3),(29,19),(29,48),(29,64),(33,3),(33,28),(33,39),(33,64),(36,18),(36,49),(40,0),(40,3),(40,64),(42,2),(42,7),(42,60),(42,65),(48,17),(48,50),(50,31),(50,36),(56,9),(56,58),(58,10),(58,29),(58,38),(58,57),(62,23),(62,44),(64,23),(64,44),(66,21),(66,26),(66,41),(66,46)]
def sourceImages : List Point := [point_44_50,point_20_26,point_20_26,point_44_50,point_3_11,point_3_11,point_30_66,point_5_6,point_7_65,point_7_65,point_5_6,point_50_48,point_38_41,point_38_41,point_50_48,point_49_6,point_49_6,point_1_55,point_19_53,point_19_53,point_1_55,point_46_8,point_46_8,point_26_16,point_26_16,point_11_36,point_7_2,point_7_2,point_11_36,point_14_18,point_14_18,point_15_48,point_40_43,point_40_43,point_15_48,point_19_14,point_0_0,point_0_0,point_19_14,point_9_41,point_9_41,point_2_19,point_31_56,point_31_56,point_22_27,point_33_56,point_33_56,point_22_27,point_3_56,point_3_56,point_40_24,point_40_24,point_15_19,point_15_19,point_26_51,point_24_29,point_24_29,point_26_51,point_32_5,point_32_5,point_31_11,point_31_11,point_11_31,point_61_47,point_61_47,point_11_31,point_4_57,point_4_57]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_14_49

theorem listed_source_points : sourcePairs.all (fun xy => decide (((11:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=68 ∧ 68=67+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 11*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,57),some (4,57)] := by decide +kernel

theorem coords_S : coords S=some (4,10) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (14,49) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(3:F)/(3*(3^2-48)),
    108*11*(3^2+16)/(3*(3^2-48)*33)) := by decide +kernel

theorem source_and_rm : (11:F)^2= -3*(3^2+144)/(3^2+16) ∧ (33:F)^2=3*(3^2-48) := by decide +kernel

theorem ordered_character : (16*((3:F)-4)^2/(3^2+16))^((67-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*67-4*(102):ℤ)=2*8^2 ∧ (102:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![19,62;39,48]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(33:F)⁻¹) • !![-2*3,3-12;2*3+24,2*3]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(8:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (8:F) • rmMatrix ≠ -((8:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((136:ℕ) • T-(4:ℕ) • S)=(16:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=34 := by
  apply exact_order P 34 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 34 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (34+1), ell.val.Prime → ell.val ∣ 34 →
        multiple (34/ell.val) (some (14,49):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((8:ℕ) • P)=17 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 17 ∣ addOrderOf ((8:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (8:ℤ) • Q=(1:ℤ) • ((136:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (17:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (8:ℤ) • Q=(2*(8:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 17 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 8 17 r a hshadow hcleared hmod
end Row3
namespace Row10
def sourcePairs : List (ℕ × ℕ) := [(3,0),(6,4),(6,63),(7,3),(7,10),(7,57),(7,64),(12,24),(12,43),(14,0),(14,33),(14,34),(15,5),(15,20),(15,47),(15,62),(17,10),(17,57),(20,23),(20,44),(21,9),(21,58),(25,14),(25,17),(25,50),(25,53),(27,12),(27,55),(29,14),(29,53),(32,16),(32,51),(36,6),(36,61),(40,15),(40,22),(40,45),(40,52),(41,21),(41,26),(41,41),(41,46),(45,3),(45,23),(45,44),(45,64),(48,21),(48,46),(50,5),(50,62),(56,10),(56,13),(56,54),(56,57),(62,2),(62,10),(62,57),(62,65),(63,24),(63,43),(64,33),(64,34),(66,9),(66,28),(66,39),(66,58)]
def sourceImages : List Point := [point_3_11,point_7_65,point_7_65,point_50_48,point_38_41,point_38_41,point_50_48,point_46_59,point_46_59,point_24_38,point_49_6,point_49_6,point_59_32,point_39_24,point_39_24,point_59_32,point_19_53,point_19_53,point_26_16,point_26_16,point_2_48,point_2_48,point_1_12,point_55_43,point_55_43,point_1_12,point_11_36,point_11_36,point_40_43,point_40_43,point_33_11,point_33_11,point_9_41,point_9_41,point_31_56,point_2_19,point_2_19,point_31_56,point_30_1,point_13_61,point_13_61,point_30_1,point_14_49,point_22_40,point_22_40,point_14_49,point_3_56,point_3_56,point_40_24,point_40_24,point_16_32,point_15_19,point_15_19,point_16_32,point_13_6,point_32_5,point_32_5,point_13_6,point_57_60,point_57_60,point_31_11,point_31_11,point_61_47,point_11_31,point_11_31,point_61_47,point_4_57,point_4_57]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_32_62

theorem listed_source_points : sourcePairs.all (fun xy => decide (((3:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=68 ∧ 68=67+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 3*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,57),some (4,57)] := by decide +kernel

theorem coords_S : coords S=some (31,56) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (32,62) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(10:F)/(3*(10^2-48)),
    108*3*(10^2+16)/(3*(10^2-48)*25)) := by decide +kernel

theorem source_and_rm : (3:F)^2= -10*(10^2+144)/(10^2+16) ∧ (25:F)^2=3*(10^2-48) := by decide +kernel

theorem ordered_character : (16*((10:F)-4)^2/(10^2+16))^((67-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*67-4*(-108):ℤ)=2*22^2 ∧ (-108:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![18,42;14,49]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(25:F)⁻¹) • !![-2*10,10-12;2*10+24,2*10]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-22:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-22:F) • rmMatrix ≠ -((-22:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((136:ℕ) • T-(4:ℕ) • S)=(44:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=68 := by
  apply exact_order P 68 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 68 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (68+1), ell.val.Prime → ell.val ∣ 68 →
        multiple (68/ell.val) (some (32,62):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((22:ℕ) • P)=34 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 17 ∣ addOrderOf ((22:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (22:ℤ) • Q=(-1:ℤ) • ((136:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (17:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (22:ℤ) • Q=(2*(22:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 17 ∣ addOrderOf ((22:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 22 17 r a hshadow hcleared hmod
end Row10
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P67
