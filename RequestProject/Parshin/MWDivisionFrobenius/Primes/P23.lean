import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P23
open Finite
local instance : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
abbrev F := ZMod 23
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_2_7 : Point := lift (some (2,7)) smooth (by decide +kernel)
def point_2_16 : Point := lift (some (2,16)) smooth (by decide +kernel)
def point_3_10 : Point := lift (some (3,10)) smooth (by decide +kernel)
def point_3_13 : Point := lift (some (3,13)) smooth (by decide +kernel)
def point_4_13 : Point := lift (some (4,13)) smooth (by decide +kernel)
def point_5_3 : Point := lift (some (5,3)) smooth (by decide +kernel)
def point_5_20 : Point := lift (some (5,20)) smooth (by decide +kernel)
def point_8_3 : Point := lift (some (8,3)) smooth (by decide +kernel)
def point_8_20 : Point := lift (some (8,20)) smooth (by decide +kernel)
def point_10_3 : Point := lift (some (10,3)) smooth (by decide +kernel)
def point_10_20 : Point := lift (some (10,20)) smooth (by decide +kernel)
def point_11_2 : Point := lift (some (11,2)) smooth (by decide +kernel)
def point_11_21 : Point := lift (some (11,21)) smooth (by decide +kernel)
def point_14_8 : Point := lift (some (14,8)) smooth (by decide +kernel)
def point_14_15 : Point := lift (some (14,15)) smooth (by decide +kernel)
def point_16_10 : Point := lift (some (16,10)) smooth (by decide +kernel)
def point_16_13 : Point := lift (some (16,13)) smooth (by decide +kernel)
def point_17_11 : Point := lift (some (17,11)) smooth (by decide +kernel)
def point_17_12 : Point := lift (some (17,12)) smooth (by decide +kernel)
def point_22_6 : Point := lift (some (22,6)) smooth (by decide +kernel)
def T : Point := point_4_13
theorem coords_T : coords T=some (4,13) := by decide +kernel
namespace Row8
def sourcePairs : List (ℕ × ℕ) := [(2,8),(2,15),(7,2),(7,11),(7,12),(7,21),(9,1),(9,5),(9,18),(9,22),(11,6),(11,11),(11,12),(11,17),(12,5),(12,18),(13,3),(13,7),(13,16),(13,20),(15,10),(15,13)]
def sourceImages : List Point := [point_16_10,point_16_10,point_11_21,point_10_3,point_10_3,point_11_21,point_17_11,point_5_3,point_5_3,point_17_11,point_8_20,point_0_0,point_0_0,point_8_20,point_2_7,point_2_7,point_11_2,point_14_15,point_14_15,point_11_2,point_5_20,point_5_20,point_4_13,point_4_13]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_22_6

theorem listed_source_points : sourcePairs.all (fun xy => decide (((4:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=24 ∧ 24=23+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 4*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,13),some (4,13)] := by decide +kernel

theorem coords_S : coords S=some (3,10) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (22,6) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(8:F)/(3*(8^2-48)),
    108*4*(8^2+16)/(3*(8^2-48)*5)) := by decide +kernel

theorem source_and_rm : (4:F)^2= -8*(8^2+144)/(8^2+16) ∧ (5:F)^2=3*(8^2-48) := by decide +kernel

theorem ordered_character : (16*((8:F)-4)^2/(8^2+16))^((23-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*23-4*(-26):ℤ)=2*12^2 ∧ (-26:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![10,14;21,13]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(5:F)⁻¹) • !![-2*8,8-12;2*8+24,2*8]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(12:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (12:F) • rmMatrix ≠ -((12:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((48:ℕ) • T-(4:ℕ) • S)=(24:ℕ) • P := by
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
        multiple (8/ell.val) (some (22,6):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((12:ℕ) • P)=2 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((12:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (12:ℤ) • Q=(-1:ℤ) • ((48:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (12:ℤ) • Q=(2*(12:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((12:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 12 1 r a hshadow hcleared hmod
end Row8
namespace Row12
def sourcePairs : List (ℕ × ℕ) := [(2,3),(2,9),(2,14),(2,20),(5,10),(5,13),(7,3),(7,20),(8,10),(8,13),(9,8),(9,15),(13,5),(13,10),(13,13),(13,18),(16,8),(16,9),(16,14),(16,15),(19,5),(19,18)]
def sourceImages : List Point := [point_16_10,point_3_10,point_3_10,point_16_10,point_3_13,point_3_13,point_10_3,point_10_3,point_10_20,point_10_20,point_17_11,point_17_11,point_14_15,point_11_2,point_11_2,point_14_15,point_14_8,point_17_12,point_17_12,point_14_8,point_16_13,point_16_13,point_4_13,point_4_13]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_17_12

theorem listed_source_points : sourcePairs.all (fun xy => decide (((11:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=24 ∧ 24=23+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 11*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,13),some (4,13)] := by decide +kernel

theorem coords_S : coords S=some (16,10) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (17,12) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(12:F)/(3*(12^2-48)),
    108*11*(12^2+16)/(3*(12^2-48)*9)) := by decide +kernel

theorem source_and_rm : (11:F)^2= -12*(12^2+144)/(12^2+16) ∧ (9:F)^2=3*(12^2-48) := by decide +kernel

theorem ordered_character : (16*((12:F)-4)^2/(12^2+16))^((23-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*23-4*(38):ℤ)=2*4^2 ∧ (38:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![10,0;3,13]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(9:F)⁻¹) • !![-2*12,12-12;2*12+24,2*12]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-4:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-4:F) • rmMatrix ≠ -((-4:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((48:ℕ) • T-(4:ℕ) • S)=(8:ℕ) • P := by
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
        multiple (24/ell.val) (some (17,12):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((4:ℕ) • P)=6 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 3 ∣ addOrderOf ((4:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (4:ℤ) • Q=(1:ℤ) • ((48:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (4:ℤ) • Q=(2*(4:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 4 3 r a hshadow hcleared hmod
end Row12
namespace Row13
def sourcePairs : List (ℕ × ℕ) := [(2,0),(5,1),(5,7),(5,16),(5,22),(7,6),(7,17),(8,11),(8,12),(11,1),(11,22),(13,4),(13,19),(15,0),(15,9),(15,14),(16,10),(16,13),(19,7),(19,16),(21,3),(21,20)]
def sourceImages : List Point := [point_3_10,point_3_13,point_2_16,point_2_16,point_3_13,point_10_3,point_10_3,point_10_20,point_10_20,point_8_20,point_8_20,point_14_15,point_14_15,point_5_20,point_22_6,point_22_6,point_17_12,point_17_12,point_16_13,point_16_13,point_8_3,point_8_3,point_4_13,point_4_13]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_11_21

theorem listed_source_points : sourcePairs.all (fun xy => decide (((5:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=24 ∧ 24=23+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 5*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,13),some (4,13)] := by decide +kernel

theorem coords_S : coords S=some (10,3) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (11,21) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(13:F)/(3*(13^2-48)),
    108*5*(13^2+16)/(3*(13^2-48)*8)) := by decide +kernel

theorem source_and_rm : (5:F)^2= -13*(13^2+144)/(13^2+16) ∧ (8:F)^2=3*(13^2-48) := by decide +kernel

theorem ordered_character : (16*((13:F)-4)^2/(13^2+16))^((23-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*23-4*(-4):ℤ)=2*10^2 ∧ (-4:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![22,8;9,1]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(8:F)⁻¹) • !![-2*13,13-12;2*13+24,2*13]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(10:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (10:F) • rmMatrix ≠ -((10:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((48:ℕ) • T-(4:ℕ) • S)=(20:ℕ) • P := by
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
        multiple (24/ell.val) (some (11,21):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((10:ℕ) • P)=12 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 3 ∣ addOrderOf ((10:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (10:ℤ) • Q=(1:ℤ) • ((48:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (10:ℤ) • Q=(2*(10:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((10:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 10 3 r a hshadow hcleared hmod
end Row13
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P23
