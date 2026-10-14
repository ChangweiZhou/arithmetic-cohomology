import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P11
open Finite
local instance : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
abbrev F := ZMod 11
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_2_2 : Point := lift (some (2,2)) smooth (by decide +kernel)
def point_2_9 : Point := lift (some (2,9)) smooth (by decide +kernel)
def point_4_1 : Point := lift (some (4,1)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_5_7 : Point := lift (some (5,7)) smooth (by decide +kernel)
def point_8_1 : Point := lift (some (8,1)) smooth (by decide +kernel)
def point_8_10 : Point := lift (some (8,10)) smooth (by decide +kernel)
def point_10_1 : Point := lift (some (10,1)) smooth (by decide +kernel)
def point_10_10 : Point := lift (some (10,10)) smooth (by decide +kernel)
def T : Point := point_4_1
theorem coords_T : coords T=some (4,1) := by decide +kernel
namespace Row3
def sourcePairs : List (ℕ × ℕ) := [(2,0),(2,2),(2,9),(3,5),(3,6),(5,0),(7,1),(7,10),(9,1),(9,10)]
def sourceImages : List Point := [point_10_10,point_8_10,point_8_10,point_4_10,point_4_10,point_5_7,point_8_1,point_8_1,point_10_1,point_10_1,point_4_1,point_4_1]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_2_2

theorem listed_source_points : sourcePairs.all (fun xy => decide (((1:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=12 ∧ 12=11+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 1*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,1),some (4,1)] := by decide +kernel

theorem coords_S : coords S=some (8,1) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (2,2) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(3:F)/(3*(3^2-48)),
    108*1*(3^2+16)/(3*(3^2-48)*2)) := by decide +kernel

theorem source_and_rm : (1:F)^2= -3*(3^2+144)/(3^2+16) ∧ (2:F)^2=3*(3^2-48) := by decide +kernel

theorem ordered_character : (16*((3:F)-4)^2/(3^2+16))^((11-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*11-4*(4):ℤ)=2*6^2 ∧ (4:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![9,8;10,2]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(2:F)⁻¹) • !![-2*3,3-12;2*3+24,2*3]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(6:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (6:F) • rmMatrix ≠ -((6:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((24:ℕ) • T-(4:ℕ) • S)=(12:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=12 := by
  apply exact_order P 12 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 12 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (12+1), ell.val.Prime → ell.val ∣ 12 →
        multiple (12/ell.val) (some (2,2):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((6:ℕ) • P)=2 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((6:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (6:ℤ) • Q=(1:ℤ) • ((24:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (6:ℤ) • Q=(2*(6:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((6:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 6 1 r a hshadow hcleared hmod
end Row3
namespace Row7
def sourcePairs : List (ℕ × ℕ) := [(2,2),(2,9),(3,3),(3,8),(5,3),(5,8),(7,2),(7,4),(7,7),(7,9)]
def sourceImages : List Point := [point_10_10,point_10_10,point_4_10,point_4_10,point_0_0,point_0_0,point_8_1,point_2_9,point_2_9,point_8_1,point_4_1,point_4_1]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_5_7

theorem listed_source_points : sourcePairs.all (fun xy => decide (((3:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=12 ∧ 12=11+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 3*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,1),some (4,1)] := by decide +kernel

theorem coords_S : coords S=some (5,7) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (5,7) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(7:F)/(3*(7^2-48)),
    108*3*(7^2+16)/(3*(7^2-48)*5)) := by decide +kernel

theorem source_and_rm : (3:F)^2= -7*(7^2+144)/(7^2+16) ∧ (5:F)^2=3*(7^2-48) := by decide +kernel

theorem ordered_character : (16*((7:F)-4)^2/(7^2+16))^((11-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*11-4*(20):ℤ)=2*2^2 ∧ (20:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![5,1;10,6]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(5:F)⁻¹) • !![-2*7,7-12;2*7+24,2*7]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(2:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (2:F) • rmMatrix ≠ -((2:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((24:ℕ) • T-(4:ℕ) • S)=(4:ℕ) • P := by
  apply coords_injective
  norm_num only [one_smul,neg_one_zsmul]
  simp only [coords_neg,coords_sub,coords_nsmul,coords_T,coords_S,coords_P]
  decide +kernel

theorem actual_order : addOrderOf P=6 := by
  apply exact_order P 6 (by decide +kernel)
  · rw [coords_P]
    decide +kernel
  · intro ell hp hd
    have hb : ell ≤ 6 := Nat.le_of_dvd (by decide +kernel) hd
    have hfinite : ∀ ell : Fin (6+1), ell.val.Prime → ell.val ∣ 6 →
        multiple (6/ell.val) (some (5,7):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((2:ℕ) • P)=3 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 3 ∣ addOrderOf ((2:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (2:ℤ) • Q=(-1:ℤ) • ((24:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2:ℤ) • Q=(2*(2:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 2 3 r a hshadow hcleared hmod
end Row7
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P11
