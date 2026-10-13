import Mathlib.Tactic
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.GlobalConjugacy.SourceSymmetry
variable {K : Type*} [Field K] [CharZero K]
def num (q i : K) := (-1-i)*q+2
def den (q i : K) := q+1-i
def T (q i : K) := num q i / den q i
def sourceN (x y : K) := 4*(x-2*y)*(x+y)*(x*x+2*x*y+10*y*y)*(5*x*x-2*x*y+2*y*y)
def sourceD (x y : K) := (x*x+2*y*y)*(x*x+8*x*y-2*y*y)*(x^4-4*x^3*y+8*x*x*y*y+8*x*y^3+4*y^4)*(17*x^4+20*x^3*y-24*x*x*y*y-40*x*y^3+68*y^4)
def actualEquation (x y : K) := 451080529^2*(sourceN x y)^2-9184114578^2*sourceD x y

theorem numerator_transform (q i : K) (hi : i^2 = -1) :
    sourceN (num q i) (den q i) = -64*sourceN q 1 := by
  simp only [sourceN, sourceD, num, den]
  linear_combination (20*i^4*q^6 + 12*i^4*q^5 + 120*i^4*q^4 - 320*i^4*q^3 - 240*i^4*q^2 + 48*i^4*q - 160*i^4 + 108*i^3*q^6 - 432*i^3*q^5 + 1080*i^3*q^4 + 2160*i^3*q^2 + 1728*i^3*q + 864*i^3 + 340*i^2*q^6 - 2712*i^2*q^5 + 2040*i^2*q^4 - 5440*i^2*q^3 - 4080*i^2*q^2 - 10848*i^2*q - 2720*i^2 + 972*i*q^6 - 3888*i*q^5 + 9720*i*q^4 + 19440*i*q^2 + 15552*i*q + 7776*i + 1280*q^6 - 2148*q^5 + 7680*q^4 - 20480*q^3 - 15360*q^2 - 8592*q - 10240)*hi

theorem denominator_transform (q i : K) (hi : i^2 = -1) :
    sourceD (num q i) (den q i) = 4096*sourceD q 1 := by
  simp only [sourceN, sourceD, num, den]
  linear_combination (17*i^10*q^12 + 88*i^10*q^11 - 352*i^10*q^10 + 880*i^10*q^9 + 2244*i^10*q^8 + 2112*i^10*q^7 + 4224*i^10*q^5 - 8976*i^10*q^4 + 7040*i^10*q^3 + 5632*i^10*q^2 + 2816*i^10*q - 1088*i^10 + 116*i^9*q^12 + 1176*i^9*q^11 - 7392*i^9*q^10 + 3344*i^9*q^9 - 17424*i^9*q^8 - 31680*i^9*q^7 - 59136*i^9*q^6 + 63360*i^9*q^5 - 69696*i^9*q^4 - 26752*i^9*q^3 - 118272*i^9*q^2 - 37632*i^9*q + 7424*i^9 - 215*i^8*q^12 + 10208*i^8*q^11 - 40832*i^8*q^10 + 102080*i^8*q^9 - 28380*i^8*q^8 + 244992*i^8*q^7 + 489984*i^8*q^5 + 113520*i^8*q^4 + 816640*i^8*q^3 + 653312*i^8*q^2 + 326656*i^8*q + 13760*i^8 - 5616*i^7*q^12 + 49248*i^7*q^11 - 199584*i^7*q^10 + 475200*i^7*q^9 - 855360*i^7*q^8 + 684288*i^7*q^7 - 1596672*i^7*q^6 - 1368576*i^7*q^5 - 3421440*i^7*q^4 - 3801600*i^7*q^3 - 3193344*i^7*q^2 - 1575936*i^7*q - 359424*i^7 - 27406*i^6*q^12 + 175120*i^6*q^11 - 700480*i^6*q^10 + 1751200*i^6*q^9 - 3617592*i^6*q^8 + 4202880*i^6*q^7 + 8405760*i^6*q^5 + 14470368*i^6*q^4 + 14009600*i^6*q^3 + 11207680*i^6*q^2 + 5603840*i^6*q + 1753984*i^6 - 68040*i^5*q^12 + 478224*i^5*q^11 - 1796256*i^5*q^10 + 5046624*i^5*q^9 - 8468064*i^5*q^8 + 9237888*i^5*q^7 - 14370048*i^5*q^6 - 18475776*i^5*q^5 - 33872256*i^5*q^4 - 40372992*i^5*q^3 - 28740096*i^5*q^2 - 15303168*i^5*q - 4354560*i^5 - 97334*i^4*q^12 + 922592*i^4*q^11 - 3690368*i^4*q^10 + 9225920*i^4*q^9 - 12848088*i^4*q^8 + 22142208*i^4*q^7 + 44284416*i^4*q^5 + 51392352*i^4*q^4 + 73807360*i^4*q^3 + 59045888*i^4*q^2 + 29522944*i^4*q + 6229376*i^4 - 81648*i^3*q^12 + 1189728*i^3*q^11 - 5388768*i^3*q^10 + 9751104*i^3*q^9 - 20015424*i^3*q^8 + 6158592*i^3*q^7 - 43110144*i^3*q^6 - 12317184*i^3*q^5 - 80061696*i^3*q^4 - 78008832*i^3*q^3 - 86220288*i^3*q^2 - 38071296*i^3*q - 5225472*i^3 - 55027*i^2*q^12 + 937816*i^2*q^11 - 3751264*i^2*q^10 + 9378160*i^2*q^9 - 7263564*i^2*q^8 + 22507584*i^2*q^7 + 45015168*i^2*q^5 + 29054256*i^2*q^4 + 75025280*i^2*q^3 + 60020224*i^2*q^2 + 30010112*i^2*q + 3521728*i^2 - 78732*i*q^12 + 157464*i*q^11 + 3464208*i*q^9 - 3464208*i*q^8 + 13856832*i*q^7 - 27713664*i*q^5 - 13856832*i*q^4 - 27713664*i*q^3 - 5038848*i*q - 5038848*i - 89315*q^12 - 360448*q^11 + 1441792*q^10 - 3604480*q^9 - 11789580*q^8 - 8650752*q^7 - 17301504*q^5 + 47158320*q^4 - 28835840*q^3 - 23068672*q^2 - 11534336*q + 5716160)*hi

theorem matrix_cube_numerator (q i : K) (hi : i^2 = -1) :
    (-1-i)*((-1-i)*num q i+2*den q i)+2*(num q i+(1-i)*den q i) = (-8*i)*q := by
  simp only [sourceN, sourceD, num, den]
  linear_combination (-i*q - 3*q + 6)*hi

theorem matrix_cube_denominator (q i : K) (hi : i^2 = -1) :
    ((-1-i)*num q i+2*den q i)+(1-i)*(num q i+(1-i)*den q i) = -8*i := by
  simp only [sourceN, sourceD, num, den]
  linear_combination (-i + 3*q + 3)*hi

theorem actual_equation_transform (q i : K) (hi : i^2 = -1) :
    actualEquation (num q i) (den q i) = 4096*actualEquation q 1 := by
  unfold actualEquation
  rw [numerator_transform q i hi, denominator_transform q i hi]
  ring

theorem source_zero_preserved (q i : K) (hi : i^2 = -1)
    (hq : actualEquation q 1 = 0) : actualEquation (num q i) (den q i) = 0 := by
  rw [actual_equation_transform q i hi, hq, mul_zero]

theorem cube_scalar_nonzero (i : K) (hi : i^2 = -1) : -8*i ≠ 0 := by
  intro hz
  have h1 : i=0 := by linear_combination (-1/8 : K)*hz
  rw [h1] at hi
  norm_num at hi

theorem source_ratio_preserved (q i : K) (hi : i^2 = -1) :
    (sourceN (num q i) (den q i))^2/sourceD (num q i) (den q i) =
      (sourceN q 1)^2/sourceD q 1 := by
  rw [numerator_transform q i hi, denominator_transform q i hi]
  by_cases h : sourceD q 1 = 0
  · simp [h]
  · field_simp
    <;> ring

/-- Homogeneous chart identities retain all pole exclusions. -/
theorem sourceN_chart (x y : K) (hy : y ≠ 0) : sourceN (x/y) 1 = sourceN x y/y^6 := by
  unfold sourceN
  field_simp
  <;> ring

theorem sourceD_chart (x y : K) (hy : y ≠ 0) : sourceD (x/y) 1 = sourceD x y/y^12 := by
  unfold sourceD
  field_simp
  <;> ring

theorem actualEquation_chart (x y : K) (hy : y ≠ 0) :
    actualEquation (x/y) 1 = actualEquation x y/y^12 := by
  unfold actualEquation
  rw [sourceN_chart x y hy, sourceD_chart x y hy]
  field_simp
  <;> ring

theorem actual_root_preserved (q i : K) (hi : i^2 = -1) (hd : den q i ≠ 0)
    (hq : actualEquation q 1 = 0) : actualEquation (T q i) 1 = 0 := by
  unfold T
  rw [actualEquation_chart _ _ hd, source_zero_preserved q i hi hq, zero_div]

theorem T_chart (x y i : K) (hy : y ≠ 0) :
    T (x/y) i = ((-1-i)*x+2*y)/(x+(1-i)*y) := by
  unfold T num den
  field_simp
  <;> ring

/-- Order three on the valid affine charts; poles are not silently removed. -/
theorem T_cubed (q i : K) (hi : i^2 = -1) (hd : den q i ≠ 0)
    (hd2 : num q i+(1-i)*den q i ≠ 0) : T (T (T q i) i) i=q := by
  have ht2 : T (T q i) i =
      ((-1-i)*num q i+2*den q i)/(num q i+(1-i)*den q i) := by
    exact T_chart (num q i) (den q i) i hd
  rw [ht2, T_chart _ _ i hd2, matrix_cube_numerator q i hi,
    matrix_cube_denominator q i hi]
  exact mul_div_cancel_left₀ q (cube_scalar_nonzero i hi)


def zN (x y : K) := -16*(x-2*y)^2*(x+y)^2
def zD (x y : K) := (x*x+2*y*y)*(x*x+8*x*y-2*y*y)
def z (q : K) := zN q 1/zD q 1

theorem z_transform_cross (q i : K) (hi : i^2 = -1) :
    zN (num q i) (den q i)*(zN q 1+4*i*zD q 1)=
      4*(i*zN q 1+12*zD q 1)*zD (num q i) (den q i) := by
  unfold zN zD num den
  linear_combination (-432*i^2*q^8 - 3456*i^2*q^7 - 6912*i^2*q^6 + 6912*i^2*q^5 + 24192*i^2*q^4 - 13824*i^2*q^3 - 27648*i^2*q^2 + 27648*i^2*q - 6912*i^2 + 1296*q^8 + 10368*q^7 + 20736*q^6 - 20736*q^5 - 72576*q^4 + 41472*q^3 + 82944*q^2 - 82944*q + 20736)*hi

theorem zN_chart (x y : K) (hy : y ≠ 0) : zN (x/y) 1=zN x y/y^4 := by
  unfold zN
  field_simp
  <;> ring

theorem zD_chart (x y : K) (hy : y ≠ 0) : zD (x/y) 1=zD x y/y^4 := by
  unfold zD
  field_simp
  <;> ring

theorem z_transform (q i : K) (hi : i^2 = -1) (hd : den q i ≠ 0)
    (hz : zD q 1 ≠ 0) (hzt : zD (num q i) (den q i) ≠ 0)
    (hp : zN q 1+4*i*zD q 1 ≠ 0) : z (T q i)=4*(i*z q+12)/(z q+4*i) := by
  unfold z T
  rw [zN_chart _ _ hd, zD_chart _ _ hd]
  have hc := z_transform_cross q i hi
  field_simp
  linear_combination hc

theorem T_not_fixed (q i : K) (hd : den q i ≠ 0) (hr : q^2+2*q-2 ≠ 0) :
    T q i ≠ q := by
  intro h
  have hx := (div_eq_iff hd).mp h
  unfold num den at hx
  apply hr
  linear_combination -hx

end ArithCoh.Parshin.GlobalConjugacy.SourceSymmetry
