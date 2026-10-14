import RequestProject.Parshin.MWDivisionFrobenius.FiniteBridge
import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes.P19
open Finite
local instance : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩
abbrev F := ZMod 19
abbrev Point := (E (F:=F)).toAffine.Point

theorem smooth : (E (F:=F)).Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel
def point_0_0 : Point := lift (some (0,0)) smooth (by decide +kernel)
def point_2_8 : Point := lift (some (2,8)) smooth (by decide +kernel)
def point_2_11 : Point := lift (some (2,11)) smooth (by decide +kernel)
def point_3_4 : Point := lift (some (3,4)) smooth (by decide +kernel)
def point_3_15 : Point := lift (some (3,15)) smooth (by decide +kernel)
def point_4_9 : Point := lift (some (4,9)) smooth (by decide +kernel)
def point_4_10 : Point := lift (some (4,10)) smooth (by decide +kernel)
def point_6_2 : Point := lift (some (6,2)) smooth (by decide +kernel)
def point_6_17 : Point := lift (some (6,17)) smooth (by decide +kernel)
def point_7_8 : Point := lift (some (7,8)) smooth (by decide +kernel)
def point_7_11 : Point := lift (some (7,11)) smooth (by decide +kernel)
def point_10_8 : Point := lift (some (10,8)) smooth (by decide +kernel)
def point_10_11 : Point := lift (some (10,11)) smooth (by decide +kernel)
def point_11_9 : Point := lift (some (11,9)) smooth (by decide +kernel)
def point_11_10 : Point := lift (some (11,10)) smooth (by decide +kernel)
def point_14_1 : Point := lift (some (14,1)) smooth (by decide +kernel)
def point_14_18 : Point := lift (some (14,18)) smooth (by decide +kernel)
def point_18_3 : Point := lift (some (18,3)) smooth (by decide +kernel)
def point_18_16 : Point := lift (some (18,16)) smooth (by decide +kernel)
def T : Point := point_4_9
theorem coords_T : coords T=some (4,9) := by decide +kernel
namespace Row1
def sourcePairs : List (ℕ × ℕ) := [(1,6),(1,13),(2,6),(2,13),(6,7),(6,12),(7,1),(7,18),(8,1),(8,18),(9,0),(12,0),(12,5),(12,14),(15,5),(15,7),(15,12),(15,14)]
def sourceImages : List Point := [point_2_8,point_2_8,point_4_10,point_4_10,point_6_2,point_6_2,point_18_16,point_18_16,point_7_11,point_7_11,point_7_8,point_2_11,point_18_3,point_18_3,point_3_4,point_10_8,point_10_8,point_3_4,point_4_9,point_4_9]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_18_3

theorem listed_source_points : sourcePairs.all (fun xy => decide (((5:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=20 ∧ 20=19+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 5*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,9),some (4,9)] := by decide +kernel

theorem coords_S : coords S=some (3,4) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (18,3) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(1:F)/(3*(1^2-48)),
    108*5*(1^2+16)/(3*(1^2-48)*7)) := by decide +kernel

theorem source_and_rm : (5:F)^2= -1*(1^2+144)/(1^2+16) ∧ (7:F)^2=3*(1^2-48) := by decide +kernel

theorem ordered_character : (16*((1:F)-4)^2/(1^2+16))^((19-1)/2)=(1:F) := by decide +kernel

theorem frobenius_scalar : (8*19-4*(-12):ℤ)=2*10^2 ∧ (-12:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![15,16;14,4]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(7:F)⁻¹) • !![-2*1,1-12;2*1+24,2*1]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(10:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (10:F) • rmMatrix ≠ -((10:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((40:ℕ) • T-(4:ℕ) • S)=(20:ℕ) • P := by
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
        multiple (20/ell.val) (some (18,3):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((10:ℕ) • P)=2 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((10:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (10:ℤ) • Q=(1:ℤ) • ((40:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (10:ℤ) • Q=(2*(10:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((10:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 10 1 r a hshadow hcleared hmod
def directSourcePairs : List (ℕ × ℕ) := (List.range 19).flatMap fun (x : ℕ) =>
  ((List.range 19).filter (fun (y : ℕ) => ((5:F)*x-(y:F)^2)^2=((x:F)^2+2)*((x:F)^2-8*x-2))).map (fun y => (x,y))
theorem independent_plane_census : directSourcePairs=sourcePairs := by decide +kernel
end Row1
namespace Row5
def sourcePairs : List (ℕ × ℕ) := [(1,4),(1,7),(1,12),(1,15),(2,1),(2,18),(5,4),(5,9),(5,10),(5,15),(6,9),(6,10),(7,9),(7,10),(9,9),(9,10),(12,8),(12,11)]
def sourceImages : List Point := [point_2_8,point_14_1,point_14_1,point_2_8,point_11_10,point_11_10,point_14_18,point_10_11,point_10_11,point_14_18,point_6_2,point_6_2,point_3_15,point_3_15,point_0_0,point_0_0,point_2_11,point_2_11,point_4_9,point_4_9]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_3_15

theorem listed_source_points : sourcePairs.all (fun xy => decide (((4:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=20 ∧ 20=19+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 4*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,9),some (4,9)] := by decide +kernel

theorem coords_S : coords S=none := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (3,15) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(5:F)/(3*(5^2-48)),
    108*4*(5^2+16)/(3*(5^2-48)*8)) := by decide +kernel

theorem source_and_rm : (4:F)^2= -5*(5^2+144)/(5^2+16) ∧ (8:F)^2=3*(5^2-48) := by decide +kernel

theorem ordered_character : (16*((5:F)-4)^2/(5^2+16))^((19-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*19-4*(6):ℤ)=2*8^2 ∧ (6:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![5,13;2,14]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(8:F)⁻¹) • !![-2*5,5-12;2*5+24,2*5]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(8:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (8:F) • rmMatrix ≠ -((8:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (-1:ℤ) • ((40:ℕ) • T-(4:ℕ) • S)=(16:ℕ) • P := by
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
        multiple (4/ell.val) (some (3,15):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((8:ℕ) • P)=1 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 1 ∣ addOrderOf ((8:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (8:ℤ) • Q=(-1:ℤ) • ((40:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (8:ℤ) • Q=(2*(8:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 8 1 r a hshadow hcleared hmod
end Row5
namespace Row9
def sourcePairs : List (ℕ × ℕ) := [(1,3),(1,16),(2,4),(2,7),(2,12),(2,15),(5,5),(5,14),(8,6),(8,13),(9,5),(9,7),(9,12),(9,14),(13,8),(13,11),(15,2),(15,17)]
def sourceImages : List Point := [point_14_1,point_14_1,point_11_10,point_4_10,point_4_10,point_11_10,point_14_18,point_14_18,point_6_17,point_6_17,point_0_0,point_7_8,point_7_8,point_0_0,point_11_9,point_11_9,point_10_8,point_10_8,point_4_9,point_4_9]
def S : Point := sourceImages.foldl (·+·) 0
def P : Point := point_18_16

theorem listed_source_points : sourcePairs.all (fun xy => decide (((2:F)*xy.1-(xy.2:F)^2)^2=((xy.1:F)^2+2)*((xy.1:F)^2-8*xy.1-2)))=true := by decide +kernel

theorem source_count : sourcePairs.length+2=20 ∧ 20=19+1 := by decide +kernel

theorem quotient_images : (sourceImages.map coords)=
    (sourcePairs.map (fun xy => let x : F := xy.1; let e : F := 2*x-(xy.2:F)^2;
      some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)))++[some (4,9),some (4,9)] := by decide +kernel

theorem coords_S : coords S=some (6,2) := by
  rw [S,coords_fold]
  decide +kernel

theorem coords_P : coords P=some (18,16) := by decide +kernel

theorem actual_section_coordinates : coords P=some (-144*(9:F)/(3*(9^2-48)),
    108*2*(9^2+16)/(3*(9^2-48)*2)) := by decide +kernel

theorem source_and_rm : (2:F)^2= -9*(9^2+144)/(9^2+16) ∧ (2:F)^2=3*(9^2-48) := by decide +kernel

theorem ordered_character : (16*((9:F)-4)^2/(9^2+16))^((19-1)/2)=(-1:F) := by decide +kernel

theorem frobenius_scalar : (8*19-4*(30):ℤ)=2*4^2 ∧ (30:F) ≠ 0 := by decide +kernel

/-- The reported Cartier matrix; coefficient extraction is reproduced by
the source Python checker. These are arithmetic comparisons, not an
identification of an actual positive-characteristic endomorphism. -/
def cartier : Matrix (Fin 2) (Fin 2) F := !![1,16;4,18]
def rmMatrix : Matrix (Fin 2) (Fin 2) F := (-(2:F)⁻¹) • !![-2*9,9-12;2*9+24,2*9]
theorem rm_square : rmMatrix*rmMatrix=(2:F) • (1 : Matrix (Fin 2) (Fin 2) F) := by decide +kernel
theorem cartier_signed_comparison : (2:F) • cartier=(-4:F) • rmMatrix := by decide +kernel
theorem sign_distinguished : (-4:F) • rmMatrix ≠ -((-4:F) • rmMatrix) := by decide +kernel

theorem actual_signed_shadow : (1:ℤ) • ((40:ℕ) • T-(4:ℕ) • S)=(8:ℕ) • P := by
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
        multiple (20/ell.val) (some (18,16):Coordinates F) ≠ none := by decide +kernel
    rw [coords_P]
    exact hfinite ⟨ell,by omega⟩ hp hd

theorem actual_scaled_order : addOrderOf ((4:ℕ) • P)=5 := by
  rw [addOrderOf_nsmul' P (by decide +kernel),actual_order]
  all_goals decide +kernel

theorem coefficient_modulus : 5 ∣ addOrderOf ((4:ℕ) • P) := by
  rw [actual_scaled_order]
  all_goals decide +kernel
theorem coefficient_diagnostic (Q : Point) (a : ℤ) (r : ℕ)
    (hgeom : (4:ℤ) • Q=(1:ℤ) • ((40:ℕ) • T-(4:ℕ) • S))
    (hcleared : (2^r:ℤ) • Q=a • P) : (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (4:ℤ) • Q=(2*(4:ℤ)) • P := by
    have h := hgeom.trans actual_signed_shadow
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.dyadic_coefficient_congruence P Q 4 5 r a hshadow hcleared hmod
end Row9
end ArithCoh.Parshin.MWDivisionFrobenius.Primes.P19
