import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.FocusedSectionsDenominator.HeightMaps
open Polynomial

def firstN : ℚ[X] := -48*X
def firstD : ℚ[X] := X^2 -48
def firstA : ℚ[X] := -X
def firstB : ℚ[X] := -48
theorem first_bezout : firstA*firstN+firstB*firstD=2304 := by
  unfold firstA firstN firstB firstD
  ring
theorem first_coprime : IsCoprime firstN firstD := by
  refine ⟨C (1/2304)*firstA,C (1/2304)*firstB,?_⟩
  rw [show (C (1/2304)*firstA)*firstN+(C (1/2304)*firstB)*firstD =
    C (1/2304)*(firstA*firstN+firstB*firstD) by ring,first_bezout]
  rw [← C_ofNat,← C_mul]
  norm_num
theorem first_numerator_degree : firstN.natDegree=1 := by
  unfold firstN
  compute_degree!
theorem first_denominator_degree : firstD.natDegree=2 := by
  unfold firstD
  compute_degree!
theorem first_map_degree : max firstN.natDegree firstD.natDegree=2 := by
  rw [first_numerator_degree,first_denominator_degree]
  norm_num

def secondN : ℚ[X] := -3072*X^3
def secondD : ℚ[X] := X^6 +48*X^4 -2304*X^2 -110592
def secondA : ℚ[X] := X^5 -4608*X
def secondB : ℚ[X] := 3072*X^2 -147456
theorem second_bezout : secondA*secondN+secondB*secondD=16307453952 := by
  unfold secondA secondN secondB secondD
  ring
theorem second_coprime : IsCoprime secondN secondD := by
  refine ⟨C (1/16307453952)*secondA,C (1/16307453952)*secondB,?_⟩
  rw [show (C (1/16307453952)*secondA)*secondN+(C (1/16307453952)*secondB)*secondD =
    C (1/16307453952)*(secondA*secondN+secondB*secondD) by ring,second_bezout]
  rw [← C_ofNat,← C_mul]
  norm_num
theorem second_numerator_degree : secondN.natDegree=3 := by
  unfold secondN
  compute_degree!
theorem second_denominator_degree : secondD.natDegree=6 := by
  unfold secondD
  compute_degree!
theorem second_map_degree : max secondN.natDegree secondD.natDegree=6 := by
  rw [second_numerator_degree,second_denominator_degree]
  norm_num

def sourceN : ℚ[X] := -X^3 -144*X
def sourceD : ℚ[X] := X^2 +16
def sourceA : ℚ[X] := X
def sourceB : ℚ[X] := X^2 +128
theorem source_bezout : sourceA*sourceN+sourceB*sourceD=2048 := by
  unfold sourceA sourceN sourceB sourceD
  ring
theorem source_coprime : IsCoprime sourceN sourceD := by
  refine ⟨C (1/2048)*sourceA,C (1/2048)*sourceB,?_⟩
  rw [show (C (1/2048)*sourceA)*sourceN+(C (1/2048)*sourceB)*sourceD =
    C (1/2048)*(sourceA*sourceN+sourceB*sourceD) by ring,source_bezout]
  rw [← C_ofNat,← C_mul]
  norm_num
theorem source_numerator_degree : sourceN.natDegree=3 := by
  unfold sourceN
  compute_degree!
theorem source_denominator_degree : sourceD.natDegree=2 := by
  unfold sourceD
  compute_degree!
theorem source_map_degree : max sourceN.natDegree sourceD.natDegree=3 := by
  rw [source_numerator_degree,source_denominator_degree]
  norm_num

def sumN : ℚ[X] := -3*X^8 -96*X^7 -1536*X^6 -19968*X^5 -182784*X^4 -958464*X^3 -3538944*X^2 -10616832*X -15925248
def sumD : ℚ[X] := 16*X^7 +256*X^6 +1792*X^5 -86016*X^3 -589824*X^2 -1769472*X
def sumA : ℚ[X] := 656*X^6 +31280*X^5 +210176*X^4 +542208*X^3 -11526144*X^2 -66244608*X -226492416
def sumB : ℚ[X] := 123*X^7 +7833*X^6 +150960*X^5 +1891632*X^4 +21288192*X^3 +123584256*X^2 +302469120*X +1955155968
theorem sum_bezout : sumA*sumN+sumB*sumD=3606947894919168 := by
  unfold sumA sumN sumB sumD
  ring
theorem sum_coprime : IsCoprime sumN sumD := by
  refine ⟨C (1/3606947894919168)*sumA,C (1/3606947894919168)*sumB,?_⟩
  rw [show (C (1/3606947894919168)*sumA)*sumN+(C (1/3606947894919168)*sumB)*sumD =
    C (1/3606947894919168)*(sumA*sumN+sumB*sumD) by ring,sum_bezout]
  rw [← C_ofNat,← C_mul]
  norm_num
theorem sum_numerator_degree : sumN.natDegree=8 := by
  unfold sumN
  compute_degree!
theorem sum_denominator_degree : sumD.natDegree=7 := by
  unfold sumD
  compute_degree!
theorem sum_map_degree : max sumN.natDegree sumD.natDegree=8 := by
  rw [sum_numerator_degree,sum_denominator_degree]
  norm_num

def differenceN : ℚ[X] := -3*X^8 +96*X^7 -1536*X^6 +19968*X^5 -182784*X^4 +958464*X^3 -3538944*X^2 +10616832*X -15925248
def differenceD : ℚ[X] := 16*X^7 -256*X^6 +1792*X^5 -86016*X^3 +589824*X^2 -1769472*X
def differenceA : ℚ[X] := 656*X^6 -31280*X^5 +210176*X^4 -542208*X^3 -11526144*X^2 +66244608*X -226492416
def differenceB : ℚ[X] := 123*X^7 -7833*X^6 +150960*X^5 -1891632*X^4 +21288192*X^3 -123584256*X^2 +302469120*X -1955155968
theorem difference_bezout : differenceA*differenceN+differenceB*differenceD=3606947894919168 := by
  unfold differenceA differenceN differenceB differenceD
  ring
theorem difference_coprime : IsCoprime differenceN differenceD := by
  refine ⟨C (1/3606947894919168)*differenceA,C (1/3606947894919168)*differenceB,?_⟩
  rw [show (C (1/3606947894919168)*differenceA)*differenceN+(C (1/3606947894919168)*differenceB)*differenceD =
    C (1/3606947894919168)*(differenceA*differenceN+differenceB*differenceD) by ring,difference_bezout]
  rw [← C_ofNat,← C_mul]
  norm_num
theorem difference_numerator_degree : differenceN.natDegree=8 := by
  unfold differenceN
  compute_degree!
theorem difference_denominator_degree : differenceD.natDegree=7 := by
  unfold differenceD
  compute_degree!
theorem difference_map_degree : max differenceN.natDegree differenceD.natDegree=8 := by
  rw [difference_numerator_degree,difference_denominator_degree]
  norm_num

end ArithCoh.Parshin.FocusedSectionsDenominator.HeightMaps
