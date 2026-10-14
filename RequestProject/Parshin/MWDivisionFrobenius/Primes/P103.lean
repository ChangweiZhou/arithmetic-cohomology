import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P103
open Finite
local instance : Fact (Nat.Prime 103) := ⟨by decide +kernel⟩
abbrev F := ZMod 103
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_2_51 : Point := lift (some (2,51)) smooth (by decide +kernel)
def point_2_52 : Point := lift (some (2,52)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_93 : Point := lift (some (4,93)) smooth (by decide +kernel)
def point_6_95 : Point := lift (some (6,95)) smooth (by decide +kernel)
def point_7_71 : Point := lift (some (7,71)) smooth (by decide +kernel)
def point_10_36 : Point := lift (some (10,36)) smooth (by decide +kernel)
def point_10_67 : Point := lift (some (10,67)) smooth (by decide +kernel)
def point_11_83 : Point := lift (some (11,83)) smooth (by decide +kernel)
def point_15_27 : Point := lift (some (15,27)) smooth (by decide +kernel)
def point_15_76 : Point := lift (some (15,76)) smooth (by decide +kernel)
def point_16_29 : Point := lift (some (16,29)) smooth (by decide +kernel)
def point_16_74 : Point := lift (some (16,74)) smooth (by decide +kernel)
def point_17_15 : Point := lift (some (17,15)) smooth (by decide +kernel)
def point_17_88 : Point := lift (some (17,88)) smooth (by decide +kernel)
def point_19_51 : Point := lift (some (19,51)) smooth (by decide +kernel)
def point_19_52 : Point := lift (some (19,52)) smooth (by decide +kernel)
def point_23_23 : Point := lift (some (23,23)) smooth (by decide +kernel)
def point_23_80 : Point := lift (some (23,80)) smooth (by decide +kernel)
def point_24_49 : Point := lift (some (24,49)) smooth (by decide +kernel)
def point_25_83 : Point := lift (some (25,83)) smooth (by decide +kernel)
def point_28_33 : Point := lift (some (28,33)) smooth (by decide +kernel)
def point_28_70 : Point := lift (some (28,70)) smooth (by decide +kernel)
def point_29_62 : Point := lift (some (29,62)) smooth (by decide +kernel)
def point_31_32 : Point := lift (some (31,32)) smooth (by decide +kernel)
def point_31_71 : Point := lift (some (31,71)) smooth (by decide +kernel)
def point_33_9 : Point := lift (some (33,9)) smooth (by decide +kernel)
def point_33_94 : Point := lift (some (33,94)) smooth (by decide +kernel)
def point_34_26 : Point := lift (some (34,26)) smooth (by decide +kernel)
def point_35_41 : Point := lift (some (35,41)) smooth (by decide +kernel)
def point_35_62 : Point := lift (some (35,62)) smooth (by decide +kernel)
def point_37_1 : Point := lift (some (37,1)) smooth (by decide +kernel)
def point_37_102 : Point := lift (some (37,102)) smooth (by decide +kernel)
def point_39_41 : Point := lift (some (39,41)) smooth (by decide +kernel)
def point_39_62 : Point := lift (some (39,62)) smooth (by decide +kernel)
def point_42_10 : Point := lift (some (42,10)) smooth (by decide +kernel)
def point_42_93 : Point := lift (some (42,93)) smooth (by decide +kernel)
def point_45_13 : Point := lift (some (45,13)) smooth (by decide +kernel)
def point_45_90 : Point := lift (some (45,90)) smooth (by decide +kernel)
def point_48_89 : Point := lift (some (48,89)) smooth (by decide +kernel)
def point_49_19 : Point := lift (some (49,19)) smooth (by decide +kernel)
def point_49_84 : Point := lift (some (49,84)) smooth (by decide +kernel)
def point_51_31 : Point := lift (some (51,31)) smooth (by decide +kernel)
def point_53_2 : Point := lift (some (53,2)) smooth (by decide +kernel)
def point_53_101 : Point := lift (some (53,101)) smooth (by decide +kernel)
def point_56_14 : Point := lift (some (56,14)) smooth (by decide +kernel)
def point_56_89 : Point := lift (some (56,89)) smooth (by decide +kernel)
def point_57_10 : Point := lift (some (57,10)) smooth (by decide +kernel)
def point_57_93 : Point := lift (some (57,93)) smooth (by decide +kernel)
def point_59_42 : Point := lift (some (59,42)) smooth (by decide +kernel)
def point_59_61 : Point := lift (some (59,61)) smooth (by decide +kernel)
def point_60_31 : Point := lift (some (60,31)) smooth (by decide +kernel)
def point_60_72 : Point := lift (some (60,72)) smooth (by decide +kernel)
def point_62_21 : Point := lift (some (62,21)) smooth (by decide +kernel)
def point_62_82 : Point := lift (some (62,82)) smooth (by decide +kernel)
def point_63_85 : Point := lift (some (63,85)) smooth (by decide +kernel)
def point_65_32 : Point := lift (some (65,32)) smooth (by decide +kernel)
def point_65_71 : Point := lift (some (65,71)) smooth (by decide +kernel)
def point_67_20 : Point := lift (some (67,20)) smooth (by decide +kernel)
def point_67_83 : Point := lift (some (67,83)) smooth (by decide +kernel)
def point_71_78 : Point := lift (some (71,78)) smooth (by decide +kernel)
def point_73_5 : Point := lift (some (73,5)) smooth (by decide +kernel)
def point_73_98 : Point := lift (some (73,98)) smooth (by decide +kernel)
def point_76_46 : Point := lift (some (76,46)) smooth (by decide +kernel)
def point_76_57 : Point := lift (some (76,57)) smooth (by decide +kernel)
def point_77_3 : Point := lift (some (77,3)) smooth (by decide +kernel)
def point_77_100 : Point := lift (some (77,100)) smooth (by decide +kernel)
def point_81_81 : Point := lift (some (81,81)) smooth (by decide +kernel)
def point_82_51 : Point := lift (some (82,51)) smooth (by decide +kernel)
def point_82_52 : Point := lift (some (82,52)) smooth (by decide +kernel)
def point_83_36 : Point := lift (some (83,36)) smooth (by decide +kernel)
def point_83_67 : Point := lift (some (83,67)) smooth (by decide +kernel)
def point_85_17 : Point := lift (some (85,17)) smooth (by decide +kernel)
def point_85_86 : Point := lift (some (85,86)) smooth (by decide +kernel)
def point_89_23 : Point := lift (some (89,23)) smooth (by decide +kernel)
def point_90_40 : Point := lift (some (90,40)) smooth (by decide +kernel)
def point_90_63 : Point := lift (some (90,63)) smooth (by decide +kernel)
def point_91_11 : Point := lift (some (91,11)) smooth (by decide +kernel)
def point_91_92 : Point := lift (some (91,92)) smooth (by decide +kernel)
def point_94_23 : Point := lift (some (94,23)) smooth (by decide +kernel)
def point_94_80 : Point := lift (some (94,80)) smooth (by decide +kernel)
def point_95_31 : Point := lift (some (95,31)) smooth (by decide +kernel)
def point_95_72 : Point := lift (some (95,72)) smooth (by decide +kernel)
def point_98_6 : Point := lift (some (98,6)) smooth (by decide +kernel)
def point_98_97 : Point := lift (some (98,97)) smooth (by decide +kernel)
def point_100_7 : Point := lift (some (100,7)) smooth (by decide +kernel)
def point_100_96 : Point := lift (some (100,96)) smooth (by decide +kernel)
def point_102_14 : Point := lift (some (102,14)) smooth (by decide +kernel)
def point_102_89 : Point := lift (some (102,89)) smooth (by decide +kernel)
def T : Point := point_4_93
theorem coords_T : coords T=some (4,93) := by decide +kernel
namespace Row5
def sourcePairs : List (ℕ × ℕ) := [(1,27),(1,45),(1,58),(1,76),(2,20),(2,24),(2,79),(2,83),(3,51),(3,52),(5,12),(5,37),(5,66),(5,91),(7,23),(7,80),(9,47),(9,56),(13,26),(13,77),(15,40),(15,63),(16,11),(16,92),(17,0),(17,46),(17,57),(20,2),(20,101),(21,0),(23,21),(23,82),(29,44),(29,59),(31,8),(31,51),(31,52),(31,95),(32,49),(32,54),(34,17),(34,21),(34,82),(34,86),(37,32),(37,71),(40,17),(40,86),(43,40),(43,63),(44,42),(44,61),(47,23),(47,46),(47,57),(47,80),(49,35),(49,68),(51,3),(51,46),(51,57),(51,100),(53,37),(53,66),(59,5),(59,37),(59,66),(59,98),(60,21),(60,82),(61,35),(61,68),(65,18),(65,85),(66,9),(66,94),(71,45),(71,58),(73,38),(73,65),(77,41),(77,62),(80,10),(80,93),(81,11),(81,24),(81,79),(81,92),(84,42),(84,61),(93,44),(93,59),(97,21),(97,37),(97,66),(97,82),(99,19),(99,46),(99,57),(99,84),(100,48),(100,55)]
def sourceImages : List Point := [point_65_71,point_35_41,point_35_41,point_65_71,point_42_10,point_57_10,point_57_10,point_42_10,point_94_23,point_94_23,point_77_100,point_31_32,point_31_32,point_77_100,point_85_17,point_85_17,point_16_29,point_16_29,point_19_51,point_19_51,point_31_71,point_31_71,point_82_51,point_82_51,point_73_5,point_45_13,point_45_13,point_23_80,point_23_80,point_11_83,point_23_23,point_23_23,point_100_96,point_100_96,point_100_7,point_16_74,point_16_74,point_100_7,point_10_36,point_10_36,point_33_9,point_60_72,point_60_72,point_33_9,point_29_62,point_29_62,point_48_89,point_48_89,point_83_67,point_83_67,point_10_67,point_10_67,point_94_80,point_73_98,point_73_98,point_94_80,point_82_52,point_82_52,point_0_0,point_28_70,point_28_70,point_0_0,point_76_46,point_76_46,point_53_101,point_102_89,point_102_89,point_53_101,point_76_57,point_76_57,point_19_52,point_19_52,point_17_15,point_17_15,point_15_27,point_15_27,point_37_102,point_37_102,point_42_93,point_42_93,point_34_26,point_34_26,point_81_81,point_81_81,point_65_32,point_95_31,point_95_31,point_65_32,point_57_93,point_57_93,point_45_90,point_45_90,point_56_14,point_4_10,point_4_10,point_56_14,point_17_88,point_15_76,point_15_76,point_17_88,point_89_23,point_89_23,point_4_93,point_4_93]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_100_7

theorem listed_source_points : sourcePairs.all (fun xy => decide (((38:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=104 ∧ 104=103+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 38*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,93),some (4,93)] := by decide +kernel

theorem coords_S : coords S=some (0,0) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (100,7) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(5:F)/(3*(5^2-48)),
    108*38*(5^2+16)/(3*(5^2-48)*31)) := by decide +kernel

theorem source_and_rm : (38:F)^2= -5*(5^2+144)/(5^2+16) ∧ (31:F)^2=3*(5^2-48) := by decide +kernel

theorem ordered_character : (16*((5:F)-4)^2/(5^2+16))^((103-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*103-4*(198):ℤ)=2*4^2 ∧ (198:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![97,37;41,6]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(31:F)⁻¹) • !![-2*5,5-12;2*5+24,2*5]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(4:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (4:F) • rmMatrix ≠ -((4:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((208:ℕ) • T-(4:ℕ) • S)=(8:ℕ) • P := by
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
        multiple (4/ell.val) (some (100,7):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((4:ℕ) • P)=1 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((4:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (4:ℤ) • Q=(1:ℤ) • ((208:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (4:ℤ) • Q=(2*(4:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 4 1 r a hshadow hcleared hmod
end Row5
namespace Row11
def sourcePairs : List (ℕ × ℕ) := [(2,42),(2,61),(5,42),(5,61),(7,12),(7,19),(7,84),(7,91),(9,6),(9,97),(11,42),(11,61),(13,0),(13,40),(13,63),(15,2),(15,101),(16,14),(16,47),(16,56),(16,89),(17,2),(17,36),(17,67),(17,101),(23,31),(23,72),(27,12),(27,32),(27,71),(27,91),(28,36),(28,67),(29,2),(29,101),(31,12),(31,91),(34,20),(34,83),(37,30),(37,41),(37,62),(37,73),(40,16),(40,87),(41,49),(41,54),(43,11),(43,92),(44,3),(44,100),(46,12),(46,91),(47,15),(47,24),(47,79),(47,88),(49,7),(49,96),(50,2),(50,101),(51,45),(51,58),(53,32),(53,71),(59,46),(59,57),(60,1),(60,102),(61,14),(61,89),(65,0),(66,40),(66,63),(67,8),(67,24),(67,79),(67,95),(71,15),(71,88),(73,1),(73,102),(74,17),(74,49),(74,54),(74,86),(80,31),(80,72),(84,21),(84,82),(86,43),(86,60),(93,4),(93,42),(93,61),(93,99),(95,8),(95,95),(99,7),(99,96),(100,25),(100,78)]
def sourceImages : List Point := [point_57_10,point_57_10,point_31_32,point_31_32,point_39_41,point_85_17,point_85_17,point_39_41,point_16_29,point_16_29,point_6_95,point_6_95,point_98_6,point_19_51,point_19_51,point_31_71,point_31_71,point_7_71,point_82_51,point_82_51,point_7_71,point_73_5,point_45_13,point_45_13,point_73_5,point_2_52,point_2_52,point_67_83,point_39_62,point_39_62,point_67_83,point_90_40,point_90_40,point_100_96,point_100_96,point_100_7,point_100_7,point_33_9,point_33_9,point_59_42,point_29_62,point_29_62,point_59_42,point_48_89,point_48_89,point_51_31,point_51_31,point_49_19,point_49_19,point_102_14,point_102_14,point_83_36,point_83_36,point_94_80,point_73_98,point_73_98,point_94_80,point_82_52,point_82_52,point_56_89,point_56_89,point_28_70,point_28_70,point_76_46,point_76_46,point_102_89,point_102_89,point_91_11,point_91_11,point_59_61,point_59_61,point_17_15,point_60_31,point_60_31,point_24_49,point_77_3,point_77_3,point_24_49,point_85_86,point_85_86,point_42_93,point_42_93,point_28_33,point_2_51,point_2_51,point_28_33,point_81_81,point_81_81,point_71_78,point_71_78,point_62_82,point_62_82,point_95_72,point_45_90,point_45_90,point_95_72,point_63_85,point_63_85,point_15_76,point_15_76,point_89_23,point_89_23,point_4_93,point_4_93]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_100_7

theorem listed_source_points : sourcePairs.all (fun xy => decide (((14:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=104 ∧ 104=103+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 14*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,93),some (4,93)] := by decide +kernel

theorem coords_S : coords S=some (0,0) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (100,7) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(11:F)/(3*(11^2-48)),
    108*14*(11^2+16)/(3*(11^2-48)*42)) := by decide +kernel

theorem source_and_rm : (14:F)^2= -11*(11^2+144)/(11^2+16) ∧ (42:F)^2=3*(11^2-48) := by decide +kernel

theorem ordered_character : (16*((11:F)-4)^2/(11^2+16))^((103-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*103-4*(-186):ℤ)=2*28^2 ∧ (-186:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![76,69;19,27]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(42:F)⁻¹) • !![-2*11,11-12;2*11+24,2*11]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(28:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (28:F) • rmMatrix ≠ -((28:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((208:ℕ) • T-(4:ℕ) • S)=(56:ℕ) • P := by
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
        multiple (4/ell.val) (some (100,7):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((28:ℕ) • P)=1 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((28:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (28:ℤ) • Q=(1:ℤ) • ((208:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (28:ℤ) • Q=(2*(28:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((28:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 28 1 r a hshadow hcleared hmod
end Row11
namespace Row15
def sourcePairs : List (ℕ × ℕ) := [(2,40),(2,63),(3,29),(3,74),(5,18),(5,51),(5,52),(5,85),(9,15),(9,88),(11,48),(11,55),(13,15),(13,88),(16,29),(16,74),(17,19),(17,84),(20,23),(20,80),(21,20),(21,83),(23,28),(23,38),(23,65),(23,75),(27,14),(27,47),(27,56),(27,89),(28,30),(28,37),(28,66),(28,73),(29,43),(29,60),(31,6),(31,97),(32,48),(32,55),(34,37),(34,66),(37,21),(37,82),(40,13),(40,46),(40,57),(40,90),(43,21),(43,32),(43,71),(43,82),(46,16),(46,87),(47,11),(47,39),(47,64),(47,92),(53,50),(53,53),(59,33),(59,70),(60,5),(60,40),(60,63),(60,98),(65,51),(65,52),(67,21),(67,51),(67,52),(67,82),(71,24),(71,45),(71,58),(71,79),(73,35),(73,68),(74,12),(74,35),(74,68),(74,91),(77,27),(77,51),(77,52),(77,76),(80,13),(80,90),(86,16),(86,87),(93,3),(93,100),(95,33),(95,70),(96,8),(96,95),(99,8),(99,45),(99,58),(99,95),(100,19),(100,84)]
def sourceImages : List Point := [point_57_10,point_57_10,point_94_23,point_94_23,point_31_32,point_77_100,point_77_100,point_31_32,point_16_29,point_16_29,point_6_95,point_6_95,point_19_51,point_19_51,point_7_71,point_7_71,point_73_5,point_73_5,point_91_92,point_91_92,point_37_1,point_37_1,point_23_23,point_2_52,point_2_52,point_23_23,point_67_83,point_39_62,point_39_62,point_67_83,point_67_20,point_90_40,point_90_40,point_67_20,point_100_96,point_100_96,point_16_74,point_16_74,point_62_21,point_62_21,point_60_72,point_60_72,point_59_42,point_59_42,point_48_89,point_53_2,point_53_2,point_48_89,point_83_67,point_49_19,point_49_19,point_83_67,point_98_97,point_98_97,point_73_98,point_94_80,point_94_80,point_73_98,point_49_84,point_49_84,point_102_89,point_102_89,point_91_11,point_76_57,point_76_57,point_91_11,point_17_15,point_17_15,point_24_49,point_77_3,point_77_3,point_24_49,point_37_102,point_85_86,point_85_86,point_37_102,point_42_93,point_42_93,point_2_51,point_28_33,point_28_33,point_2_51,point_34_26,point_25_83,point_25_83,point_34_26,point_81_81,point_81_81,point_62_82,point_62_82,point_45_90,point_45_90,point_33_94,point_33_94,point_90_63,point_90_63,point_17_88,point_15_76,point_15_76,point_17_88,point_35_62,point_35_62,point_4_93,point_4_93]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_71_78

theorem listed_source_points : sourcePairs.all (fun xy => decide (((35:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=104 ∧ 104=103+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 35*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,93),some (4,93)] := by decide +kernel

theorem coords_S : coords S=some (0,0) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (71,78) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(15:F)/(3*(15^2-48)),
    108*35*(15^2+16)/(3*(15^2-48)*4)) := by decide +kernel

theorem source_and_rm : (35:F)^2= -15*(15^2+144)/(15^2+16) ∧ (4:F)^2=3*(15^2-48) := by decide +kernel

theorem ordered_character : (16*((15:F)-4)^2/(15^2+16))^((103-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*103-4*(174):ℤ)=2*8^2 ∧ (174:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![73,3;54,30]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(4:F)⁻¹) • !![-2*15,15-12;2*15+24,2*15]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-8:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-8:F) • rmMatrix ≠ -((-8:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((208:ℕ) • T-(4:ℕ) • S)=(16:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=8 := by
  apply exact_order P 8 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 8 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (8+1), ell.val.Prime → ell.val ∣ 8 →
        multiple (8/ell.val) (some (71,78):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((8:ℕ) • P)=1 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((8:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (8:ℤ) • Q=(1:ℤ) • ((208:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (8:ℤ) • Q=(2*(8:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 8 1 r a hshadow hcleared hmod
end Row15
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P103
