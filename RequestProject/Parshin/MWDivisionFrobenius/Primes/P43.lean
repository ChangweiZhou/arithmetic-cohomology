import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P43
open Finite
local instance : Fact (Nat.Prime 43) := ⟨by decide +kernel⟩
abbrev F := ZMod 43
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_1_15 : Point := lift (some (1,15)) smooth (by decide +kernel)
def point_1_28 : Point := lift (some (1,28)) smooth (by decide +kernel)
def point_3_21 : Point := lift (some (3,21)) smooth (by decide +kernel)
def point_3_22 : Point := lift (some (3,22)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_33 : Point := lift (some (4,33)) smooth (by decide +kernel)
def point_5_16 : Point := lift (some (5,16)) smooth (by decide +kernel)
def point_8_5 : Point := lift (some (8,5)) smooth (by decide +kernel)
def point_8_38 : Point := lift (some (8,38)) smooth (by decide +kernel)
def point_9_6 : Point := lift (some (9,6)) smooth (by decide +kernel)
def point_9_37 : Point := lift (some (9,37)) smooth (by decide +kernel)
def point_10_12 : Point := lift (some (10,12)) smooth (by decide +kernel)
def point_10_31 : Point := lift (some (10,31)) smooth (by decide +kernel)
def point_11_22 : Point := lift (some (11,22)) smooth (by decide +kernel)
def point_13_11 : Point := lift (some (13,11)) smooth (by decide +kernel)
def point_13_32 : Point := lift (some (13,32)) smooth (by decide +kernel)
def point_17_11 : Point := lift (some (17,11)) smooth (by decide +kernel)
def point_17_32 : Point := lift (some (17,32)) smooth (by decide +kernel)
def point_18_19 : Point := lift (some (18,19)) smooth (by decide +kernel)
def point_18_24 : Point := lift (some (18,24)) smooth (by decide +kernel)
def point_19_8 : Point := lift (some (19,8)) smooth (by decide +kernel)
def point_19_35 : Point := lift (some (19,35)) smooth (by decide +kernel)
def point_20_15 : Point := lift (some (20,15)) smooth (by decide +kernel)
def point_20_28 : Point := lift (some (20,28)) smooth (by decide +kernel)
def point_22_15 : Point := lift (some (22,15)) smooth (by decide +kernel)
def point_22_28 : Point := lift (some (22,28)) smooth (by decide +kernel)
def point_27_19 : Point := lift (some (27,19)) smooth (by decide +kernel)
def point_28_4 : Point := lift (some (28,4)) smooth (by decide +kernel)
def point_28_39 : Point := lift (some (28,39)) smooth (by decide +kernel)
def point_29_21 : Point := lift (some (29,21)) smooth (by decide +kernel)
def point_29_22 : Point := lift (some (29,22)) smooth (by decide +kernel)
def point_31_20 : Point := lift (some (31,20)) smooth (by decide +kernel)
def point_31_23 : Point := lift (some (31,23)) smooth (by decide +kernel)
def point_36_14 : Point := lift (some (36,14)) smooth (by decide +kernel)
def point_37_17 : Point := lift (some (37,17)) smooth (by decide +kernel)
def point_37_26 : Point := lift (some (37,26)) smooth (by decide +kernel)
def point_41_19 : Point := lift (some (41,19)) smooth (by decide +kernel)
def point_41_24 : Point := lift (some (41,24)) smooth (by decide +kernel)
def T : Point := point_4_33
theorem coords_T : coords T=some (4,33) := by decide +kernel
namespace Row2
def sourcePairs : List (ℕ × ℕ) := [(1,5),(1,19),(1,24),(1,38),(5,3),(5,40),(8,3),(8,40),(13,13),(13,30),(14,16),(14,17),(14,26),(14,27),(16,11),(16,32),(17,2),(17,41),(21,14),(21,16),(21,27),(21,29),(29,7),(29,36),(31,2),(31,41),(35,18),(35,25),(38,9),(38,15),(38,28),(38,34),(39,14),(39,18),(39,25),(39,29),(40,6),(40,15),(40,28),(40,37),(42,10),(42,33)]
def sourceImages : List Point := [point_18_24,point_22_28,point_22_28,point_18_24,point_29_21,point_29_21,point_31_20,point_31_20,point_3_21,point_3_21,point_3_22,point_8_5,point_8_5,point_3_22,point_10_12,point_10_12,point_29_22,point_29_22,point_0_0,point_13_11,point_13_11,point_0_0,point_19_35,point_19_35,point_11_22,point_11_22,point_17_11,point_17_11,point_37_26,point_8_38,point_8_38,point_37_26,point_5_16,point_27_19,point_27_19,point_5_16,point_4_10,point_17_32,point_17_32,point_4_10,point_28_39,point_28_39,point_4_33,point_4_33]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_10_31

theorem listed_source_points : sourcePairs.all (fun xy => decide (((21:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=44 ∧ 44=43+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 21*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,33),some (4,33)] := by decide +kernel

theorem coords_S : coords S=some (10,31) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (10,31) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(2:F)/(3*(2^2-48)),
    108*21*(2^2+16)/(3*(2^2-48)*13)) := by decide +kernel

theorem source_and_rm : (21:F)^2= -2*(2^2+144)/(2^2+16) ∧ (13:F)^2=3*(2^2-48) := by decide +kernel

theorem ordered_character : (16*((2:F)-4)^2/(2^2+16))^((43-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*43-4*(84):ℤ)=2*2^2 ∧ (84:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![40,14;21,3]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(13:F)⁻¹) • !![-2*2,2-12;2*2+24,2*2]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(2:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (2:F) • rmMatrix ≠ -((2:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((88:ℕ) • T-(4:ℕ) • S)=(4:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=22 := by
  apply exact_order P 22 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 22 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (22+1), ell.val.Prime → ell.val ∣ 22 →
        multiple (22/ell.val) (some (10,31):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((2:ℕ) • P)=11 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 11 ∣ addOrderOf ((2:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (2:ℤ) • Q=(-1:ℤ) • ((88:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (11:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2:ℤ) • Q=(2*(2:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 11 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 2 11 r a hshadow hcleared hmod
def directSourcePairs : List (ℕ × ℕ) := (List.range 43).flatMap fun (x : ℕ) =>
  ((List.range 43).filter (fun (y : ℕ) => ((21:F)*x-(y:F)^2)^2=((x:F)^2+2)*((x:F)^2-8*x-2))).map (fun y => (x,y))
theorem independent_plane_census : directSourcePairs=sourcePairs := by decide +kernel
end Row2
namespace Row5
def sourcePairs : List (ℕ × ℕ) := [(1,7),(1,10),(1,33),(1,36),(5,13),(5,19),(5,24),(5,30),(7,19),(7,24),(8,14),(8,29),(14,4),(14,7),(14,36),(14,39),(16,17),(16,26),(18,0),(18,4),(18,39),(21,5),(21,38),(29,17),(29,26),(31,21),(31,22),(33,1),(33,10),(33,33),(33,42),(35,5),(35,38),(39,5),(39,14),(39,29),(39,38),(40,0),(42,5),(42,16),(42,27),(42,38)]
def sourceImages : List Point := [point_22_28,point_18_24,point_18_24,point_22_28,point_29_21,point_19_8,point_19_8,point_29_21,point_37_17,point_37_17,point_1_28,point_1_28,point_3_22,point_8_5,point_8_5,point_3_22,point_10_12,point_10_12,point_1_15,point_36_14,point_36_14,point_13_11,point_13_11,point_19_35,point_19_35,point_9_37,point_9_37,point_41_24,point_13_32,point_13_32,point_41_24,point_17_11,point_17_11,point_5_16,point_27_19,point_27_19,point_5_16,point_17_32,point_28_39,point_20_15,point_20_15,point_28_39,point_4_33,point_4_33]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_31_23

theorem listed_source_points : sourcePairs.all (fun xy => decide (((10:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=44 ∧ 44=43+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 10*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,33),some (4,33)] := by decide +kernel

theorem coords_S : coords S=some (4,33) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (31,23) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(5:F)/(3*(5^2-48)),
    108*10*(5^2+16)/(3*(5^2-48)*19)) := by decide +kernel

theorem source_and_rm : (10:F)^2= -5*(5^2+144)/(5^2+16) ∧ (19:F)^2=3*(5^2-48) := by decide +kernel

theorem ordered_character : (16*((5:F)-4)^2/(5^2+16))^((43-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*43-4*(78):ℤ)=2*4^2 ∧ (78:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![8,40;33,35]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(19:F)⁻¹) • !![-2*5,5-12;2*5+24,2*5]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-4:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-4:F) • rmMatrix ≠ -((-4:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((88:ℕ) • T-(4:ℕ) • S)=(8:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=11 := by
  apply exact_order P 11 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 11 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (11+1), ell.val.Prime → ell.val ∣ 11 →
        multiple (11/ell.val) (some (31,23):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((4:ℕ) • P)=11 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 11 ∣ addOrderOf ((4:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (4:ℤ) • Q=(-1:ℤ) • ((88:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (11:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (4:ℤ) • Q=(2*(4:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 11 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 4 11 r a hshadow hcleared hmod
end Row5
namespace Row14
def sourcePairs : List (ℕ × ℕ) := [(1,21),(1,22),(7,3),(7,40),(8,2),(8,8),(8,35),(8,41),(13,16),(13,27),(14,0),(16,5),(16,38),(17,7),(17,17),(17,26),(17,36),(18,2),(18,41),(20,0),(20,16),(20,27),(21,1),(21,42),(25,1),(25,42),(28,4),(28,39),(29,2),(29,7),(29,36),(29,41),(38,5),(38,13),(38,30),(38,38),(39,2),(39,41),(40,21),(40,22),(42,6),(42,37)]
def sourceImages : List Point := [point_22_28,point_22_28,point_37_17,point_37_17,point_31_20,point_1_28,point_1_28,point_31_20,point_28_4,point_28_4,point_3_22,point_10_12,point_10_12,point_20_28,point_29_22,point_29_22,point_20_28,point_1_15,point_1_15,point_9_6,point_10_31,point_10_31,point_13_11,point_13_11,point_41_19,point_41_19,point_22_15,point_22_15,point_19_35,point_18_19,point_18_19,point_19_35,point_37_26,point_8_38,point_8_38,point_37_26,point_27_19,point_27_19,point_4_10,point_4_10,point_20_15,point_20_15,point_4_33,point_4_33]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_28_39

theorem listed_source_points : sourcePairs.all (fun xy => decide (((15:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=44 ∧ 44=43+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 15*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,33),some (4,33)] := by decide +kernel

theorem coords_S : coords S=some (18,24) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (28,39) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(14:F)/(3*(14^2-48)),
    108*15*(14^2+16)/(3*(14^2-48)*10)) := by decide +kernel

theorem source_and_rm : (15:F)^2= -14*(14^2+144)/(14^2+16) ∧ (10:F)^2=3*(14^2-48) := by decide +kernel

theorem ordered_character : (16*((14:F)-4)^2/(14^2+16))^((43-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*43-4*(36):ℤ)=2*10^2 ∧ (36:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![29,1;26,14]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(10:F)⁻¹) • !![-2*14,14-12;2*14+24,2*14]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-10:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-10:F) • rmMatrix ≠ -((-10:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((88:ℕ) • T-(4:ℕ) • S)=(20:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=44 := by
  apply exact_order P 44 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 44 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (44+1), ell.val.Prime → ell.val ∣ 44 →
        multiple (44/ell.val) (some (28,39):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((10:ℕ) • P)=22 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 11 ∣ addOrderOf ((10:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (10:ℤ) • Q=(-1:ℤ) • ((88:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (11:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (10:ℤ) • Q=(2*(10:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 11 ∣ addOrderOf ((10:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 10 11 r a hshadow hcleared hmod
end Row14
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P43
