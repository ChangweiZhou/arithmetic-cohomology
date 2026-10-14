import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P31
open Finite
local instance : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩
abbrev F := ZMod 31
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_1_14 : Point := lift (some (1,14)) smooth (by decide +kernel)
def point_1_17 : Point := lift (some (1,17)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_4_21 : Point := lift (some (4,21)) smooth (by decide +kernel)
def point_9_2 : Point := lift (some (9,2)) smooth (by decide +kernel)
def point_9_29 : Point := lift (some (9,29)) smooth (by decide +kernel)
def point_10_6 : Point := lift (some (10,6)) smooth (by decide +kernel)
def point_10_25 : Point := lift (some (10,25)) smooth (by decide +kernel)
def point_11_2 : Point := lift (some (11,2)) smooth (by decide +kernel)
def point_11_29 : Point := lift (some (11,29)) smooth (by decide +kernel)
def point_12_10 : Point := lift (some (12,10)) smooth (by decide +kernel)
def point_12_21 : Point := lift (some (12,21)) smooth (by decide +kernel)
def point_13_12 : Point := lift (some (13,12)) smooth (by decide +kernel)
def point_13_19 : Point := lift (some (13,19)) smooth (by decide +kernel)
def point_14_7 : Point := lift (some (14,7)) smooth (by decide +kernel)
def point_14_24 : Point := lift (some (14,24)) smooth (by decide +kernel)
def point_15_10 : Point := lift (some (15,10)) smooth (by decide +kernel)
def point_15_21 : Point := lift (some (15,21)) smooth (by decide +kernel)
def point_23_25 : Point := lift (some (23,25)) smooth (by decide +kernel)
def point_24_11 : Point := lift (some (24,11)) smooth (by decide +kernel)
def point_24_20 : Point := lift (some (24,20)) smooth (by decide +kernel)
def point_25_3 : Point := lift (some (25,3)) smooth (by decide +kernel)
def point_25_28 : Point := lift (some (25,28)) smooth (by decide +kernel)
def point_26_4 : Point := lift (some (26,4)) smooth (by decide +kernel)
def point_26_27 : Point := lift (some (26,27)) smooth (by decide +kernel)
def point_28_15 : Point := lift (some (28,15)) smooth (by decide +kernel)
def point_28_16 : Point := lift (some (28,16)) smooth (by decide +kernel)
def point_29_6 : Point := lift (some (29,6)) smooth (by decide +kernel)
def point_29_25 : Point := lift (some (29,25)) smooth (by decide +kernel)
def T : Point := point_4_21
theorem coords_T : coords T=some (4,21) := by decide +kernel
namespace Row11
def sourcePairs : List (ℕ × ℕ) := [(1,10),(1,21),(10,7),(10,10),(10,21),(10,24),(13,11),(13,12),(13,19),(13,20),(15,1),(15,30),(16,1),(16,15),(16,16),(16,30),(17,4),(17,27),(19,6),(19,25),(20,15),(20,16),(22,3),(22,28),(23,6),(23,25),(25,2),(25,29),(28,2),(28,29)]
def sourceImages : List Point := [point_15_21,point_15_21,point_4_10,point_25_28,point_25_28,point_4_10,point_10_6,point_14_24,point_14_24,point_10_6,point_10_25,point_10_25,point_28_15,point_9_2,point_9_2,point_28_15,point_24_20,point_24_20,point_24_11,point_24_11,point_29_25,point_29_25,point_29_6,point_29_6,point_25_3,point_25_3,point_1_17,point_1_17,point_26_27,point_26_27,point_4_21,point_4_21]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_14_7

theorem listed_source_points : sourcePairs.all (fun xy => decide (((9:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=32 ∧ 32=31+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 9*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,21),some (4,21)] := by decide +kernel

theorem coords_S : coords S=some (14,24) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (14,7) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(11:F)/(3*(11^2-48)),
    108*9*(11^2+16)/(3*(11^2-48)*8)) := by decide +kernel

theorem source_and_rm : (9:F)^2= -11*(11^2+144)/(11^2+16) ∧ (8:F)^2=3*(11^2-48) := by decide +kernel

theorem ordered_character : (16*((11:F)-4)^2/(11^2+16))^((31-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*31-4*(60):ℤ)=2*2^2 ∧ (60:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![5,27;29,26]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(8:F)⁻¹) • !![-2*11,11-12;2*11+24,2*11]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-2:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-2:F) • rmMatrix ≠ -((-2:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((64:ℕ) • T-(4:ℕ) • S)=(4:ℕ) • P := by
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
        multiple (8/ell.val) (some (14,7):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((2:ℕ) • P)=4 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((2:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (2:ℤ) • Q=(1:ℤ) • ((64:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2:ℤ) • Q=(2*(2:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 2 1 r a hshadow hcleared hmod
end Row11
namespace Row12
def sourcePairs : List (ℕ × ℕ) := [(1,3),(1,28),(2,5),(2,9),(2,22),(2,26),(10,10),(10,21),(11,11),(11,20),(12,12),(12,19),(15,0),(15,12),(15,19),(16,3),(16,8),(16,23),(16,28),(17,9),(17,13),(17,18),(17,22),(20,12),(20,19),(22,11),(22,20),(23,12),(23,19),(25,0)]
def sourceImages : List Point := [point_15_21,point_15_21,point_12_10,point_15_10,point_15_10,point_12_10,point_4_10,point_4_10,point_23_25,point_23_25,point_11_2,point_11_2,point_10_25,point_0_0,point_0_0,point_9_2,point_28_15,point_28_15,point_9_2,point_24_20,point_11_29,point_11_29,point_24_20,point_12_21,point_12_21,point_26_4,point_26_4,point_25_3,point_25_3,point_28_16,point_4_21,point_4_21]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_25_3

theorem listed_source_points : sourcePairs.all (fun xy => decide (((11:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=32 ∧ 32=31+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 11*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,21),some (4,21)] := by decide +kernel

theorem coords_S : coords S=some (0,0) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (25,3) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(12:F)/(3*(12^2-48)),
    108*11*(12^2+16)/(3*(12^2-48)*3)) := by decide +kernel

theorem source_and_rm : (11:F)^2= -12*(12^2+144)/(12^2+16) ∧ (3:F)^2=3*(12^2-48) := by decide +kernel

theorem ordered_character : (16*((12:F)-4)^2/(12^2+16))^((31-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*31-4*(30):ℤ)=2*8^2 ∧ (30:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![30,0;2,1]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(3:F)⁻¹) • !![-2*12,12-12;2*12+24,2*12]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-8:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-8:F) • rmMatrix ≠ -((-8:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((64:ℕ) • T-(4:ℕ) • S)=(16:ℕ) • P := by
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
        multiple (8/ell.val) (some (25,3):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((8:ℕ) • P)=1 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((8:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (8:ℤ) • Q=(-1:ℤ) • ((64:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (8:ℤ) • Q=(2*(8:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 8 1 r a hshadow hcleared hmod
end Row12
namespace Row16
def sourcePairs : List (ℕ × ℕ) := [(1,14),(1,17),(2,9),(2,22),(10,11),(10,15),(10,16),(10,20),(13,10),(13,21),(16,4),(16,27),(17,5),(17,26),(19,15),(19,16),(20,9),(20,22),(22,7),(22,24),(23,13),(23,18),(24,9),(24,22),(25,7),(25,14),(25,17),(25,24),(28,10),(28,21)]
def sourceImages : List Point := [point_13_19,point_13_19,point_12_10,point_12_10,point_25_28,point_4_10,point_4_10,point_25_28,point_14_24,point_14_24,point_28_15,point_28_15,point_11_29,point_11_29,point_13_12,point_13_12,point_29_25,point_29_25,point_29_6,point_29_6,point_9_29,point_9_29,point_1_14,point_1_14,point_28_16,point_1_17,point_1_17,point_28_16,point_26_27,point_26_27,point_4_21,point_4_21]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_13_19

theorem listed_source_points : sourcePairs.all (fun xy => decide (((8:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=32 ∧ 32=31+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 8*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,21),some (4,21)] := by decide +kernel

theorem coords_S : coords S=some (10,6) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (13,19) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(16:F)/(3*(16^2-48)),
    108*8*(16^2+16)/(3*(16^2-48)*2)) := by decide +kernel

theorem source_and_rm : (8:F)^2= -16*(16^2+144)/(16^2+16) ∧ (2:F)^2=3*(16^2-48) := by decide +kernel

theorem ordered_character : (16*((16:F)-4)^2/(16^2+16))^((31-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*31-4*(54):ℤ)=2*4^2 ∧ (54:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![30,4;25,1]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(2:F)⁻¹) • !![-2*16,16-12;2*16+24,2*16]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-4:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-4:F) • rmMatrix ≠ -((-4:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((64:ℕ) • T-(4:ℕ) • S)=(8:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=32 := by
  apply exact_order P 32 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 32 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (32+1), ell.val.Prime → ell.val ∣ 32 →
        multiple (32/ell.val) (some (13,19):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((4:ℕ) • P)=8 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((4:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (4:ℤ) • Q=(1:ℤ) • ((64:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (4:ℤ) • Q=(2*(4:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 4 1 r a hshadow hcleared hmod
end Row16
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P31
