import RequestProject.Parshin.GlobalConjugacy.SourceSymmetry
import Mathlib.Tactic
/-! Raw HSS FACTORED inventory conjugacy. The independent checker identifies
these inventories with the pinned raw HSS formula and ordered root parameters.
This module proves their conjugacy, retaining every leading coefficient. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.GlobalConjugacy.RawScalar
open SourceSymmetry
variable {K : Type*} [Field K] [CharZero K]

def f0 (q y i : K) : K := q - 2*y

def f1 (q y i : K) : K := q + y

def f2 (q y i : K) : K := 3*i*y + q + y

def f3 (q y i : K) : K := -2*i*q*y + i*y^2 + q^2 - y^2

def f4 (q y i : K) : K := q^2 + 8*q*y/7 - 8*y^2/7

def f5 (q y i : K) : K := 2*i*q*y - i*y^2 + q^2 - y^2

def f6 (q y i : K) : K := q^2 - 10*q*y - 2*y^2

def f7 (q y i : K) : K := 6*i*q*y/13 + 24*i*y^2/13 + q^2 - 4*q*y/13 + 10*y^2/13

def f8 (q y i : K) : K := q^3 + 8*q^2*y + 10*q*y^2 + 12*y^3

def f9 (q y i : K) : K := -3*i*y + q + y

def f10 (q y i : K) : K := q^2 + 2*q*y - 2*y^2

def f11 (q y i : K) : K := -6*i*q*y/13 - 24*i*y^2/13 + q^2 - 4*q*y/13 + 10*y^2/13

def f12 (q y i : K) : K := -3*i*y/5 + q - y/5

def f13 (q y i : K) : K := -6*i*q*y + 6*i*y^2 + q^2 - 2*q*y

def f14 (q y i : K) : K := 10*i*q*y/17 - 2*i*y^2/17 + q^2 + 6*q*y/17 - 8*y^2/17

def f15 (q y i : K) : K := 114*i*q*y/73 - 66*i*y^2/73 + q^2 + 158*q*y/73 - 176*y^2/73

def f16 (q y i : K) : K := -5*i*q^2*y - 10*i*q*y^2 - 14*i*y^3 + q^3 - 5*q^2*y - 16*q*y^2 - 10*y^3

theorem f0_transform (q i : K) (hi : i^2 = -1) :
    f0 (num q i) (den q i) i=(-i - 3)*f12 q 1 i := by
  simp only [f0, f12, num, den]
  linear_combination (-3/5)*hi

theorem f1_transform (q i : K) (hi : i^2 = -1) :
    f1 (num q i) (den q i) i=(-i)*f2 q 1 i := by
  simp only [f1, f2, num, den]
  linear_combination (3)*hi

theorem f2_transform (q i : K) (hi : i^2 = -1) :
    f2 (num q i) (den q i) i=(2*i)*f9 q 1 i := by
  simp only [f2, f9, num, den]
  linear_combination (3)*hi

theorem f3_transform (q i : K) (hi : i^2 = -1) :
    f3 (num q i) (den q i) i=(5*i - 3)*f14 q 1 i := by
  simp only [f3, f14, num, den]
  linear_combination (-2*i*q + i + 3*q^2 - 84*q/17 + 27/17)*hi

theorem f4_transform (q i : K) (hi : i^2 = -1) :
    f4 (num q i) (den q i) i=(6*i/7 - 16/7)*f15 q 1 i := by
  simp only [f4, f15, num, den]
  linear_combination (q^2 - 100*q/511 - 188/511)*hi

theorem f5_transform (q i : K) (hi : i^2 = -1) :
    f5 (num q i) (den q i) i=(1 - i)*f13 q 1 i := by
  simp only [f5, f13, num, den]
  linear_combination (2*i*q - i - q^2 - 4*q + 3)*hi

theorem f6_transform (q i : K) (hi : i^2 = -1) :
    f6 (num q i) (den q i) i=(12*i + 8)*f7 q 1 i := by
  simp only [f6, f7, num, den]
  linear_combination (q^2 - 202*q/13 - 314/13)*hi

theorem f7_transform (q i : K) (hi : i^2 = -1) :
    f7 (num q i) (den q i) i=(48*i/13 + 20/13)*f11 q 1 i := by
  simp only [f7, f11, num, den]
  linear_combination (6*i*q/13 + 24*i/13 + 7*q^2/13 - 388*q/169 + 502/169)*hi

theorem f8_transform (q i : K) (hi : i^2 = -1) :
    f8 (num q i) (den q i) i=(4*i + 4)*f16 q 1 i := by
  simp only [f8, f16, num, den]
  linear_combination (-i*q^3 - 8*i*q^2 - 10*i*q - 12*i + 5*q^3 + 38*q^2 + 118*q + 112)*hi

theorem f9_transform (q i : K) (hi : i^2 = -1) :
    f9 (num q i) (den q i) i=(-4*i)*f1 q 1 i := by
  simp only [f9, f1, num, den]
  linear_combination (3)*hi

theorem f10_transform (q i : K) (hi : i^2 = -1) :
    f10 (num q i) (den q i) i=(-4)*f10 q 1 i := by
  simp only [f10, f10, num, den]
  linear_combination (q^2 + 2*q - 2)*hi

theorem f11_transform (q i : K) (hi : i^2 = -1) :
    f11 (num q i) (den q i) i=(12*i/13 + 8/13)*f6 q 1 i := by
  simp only [f11, f6, num, den]
  linear_combination (-6*i*q/13 - 24*i/13 + 19*q^2/13 + 44*q/13 + 70/13)*hi

def oldCN (i : K) : K := 2967552*i + 580608
def newCN (i : K) : K := -2168064*i - 1538352
def commonCD (i : K) : K := 6554*i + 4449
def transformCN (i : K) : K := 64*i^12*(1 - i)*(-i - 3)^3*(6*i/7 - 16/7)*(48*i/13 + 20/13)^3*(4*i + 4)*(5*i - 3)*(12*i + 8)^3
def transformCD (i : K) : K := 68719476736*i^14*(12*i/13 + 8/13)^7
def squareConstant (i : K) : K := (122+597*i)/1024

theorem retained_constant (i : K) (hi : i^2 = -1) :
    oldCN i*transformCN i=newCN i*transformCD i*(squareConstant i)^2 := by
  unfold oldCN transformCN newCN transformCD squareConstant
  linear_combination (622198511873556480*i^24/2197 + 5711151123117637632*i^23/2197 + 2204529984446079965331456*i^22/62748517 + 9868397744033475135012864*i^21/62748517 + 21073341275351538072551424*i^20/62748517 + 25052981268411050323083264*i^19/62748517 + 1315418667966564365500416*i^18/4826809 + 5921591208976626644680704*i^17/62748517 + 94858558054033161977856*i^16/62748517 - 772404547000401169219584*i^15/62748517 - 304732448546039135207424*i^14/62748517 - 1777486388841676800*i^13/2197 - 112717121716224000*i^12/2197)*hi

def oldN (q y i : K) : K := oldCN i*(f0 q y i)^3*(f1 q y i)^6*(f2 q y i)^6*(f3 q y i)^1*(f4 q y i)^1*(f5 q y i)^1*(f6 q y i)^3*(f7 q y i)^3*(f8 q y i)^1

def oldD (q y i : K) : K := commonCD i*(f9 q y i)^14*(f10 q y i)^4*(f11 q y i)^7

def newN (q y i : K) : K := newCN i*(f12 q y i)^3*(f1 q y i)^6*(f2 q y i)^6*(f13 q y i)^1*(f14 q y i)^1*(f15 q y i)^1*(f6 q y i)^3*(f7 q y i)^3*(f16 q y i)^1

def newD (q y i : K) : K := commonCD i*(f9 q y i)^14*(f10 q y i)^4*(f11 q y i)^7

def oldNAfter (q i : K) : K := oldCN i*transformCN i*(f12 q 1 i)^3*(f2 q 1 i)^6*(f9 q 1 i)^6*(f14 q 1 i)^1*(f15 q 1 i)^1*(f13 q 1 i)^1*(f7 q 1 i)^3*(f11 q 1 i)^3*(f16 q 1 i)^1

theorem oldN_transform (q i : K) (hi : i^2 = -1) : oldN (num q i) (den q i) i=oldNAfter q i := by
  unfold oldN
  rw [f0_transform q i hi]
  rw [f1_transform q i hi]
  rw [f2_transform q i hi]
  rw [f3_transform q i hi]
  rw [f4_transform q i hi]
  rw [f5_transform q i hi]
  rw [f6_transform q i hi]
  rw [f7_transform q i hi]
  rw [f8_transform q i hi]
  unfold oldNAfter transformCN
  ring

def oldDAfter (q i : K) : K := commonCD i*transformCD i*(f1 q 1 i)^14*(f10 q 1 i)^4*(f6 q 1 i)^7

theorem oldD_transform (q i : K) (hi : i^2 = -1) : oldD (num q i) (den q i) i=oldDAfter q i := by
  unfold oldD
  rw [f9_transform q i hi]
  rw [f10_transform q i hi]
  rw [f11_transform q i hi]
  unfold oldDAfter transformCD
  ring

def Wnum (q i : K) := squareConstant i*(f9 q 1 i)^10*(f11 q 1 i)^5
def Wden (q i : K) := (f1 q 1 i)^10*(f6 q 1 i)^5

theorem raw_conjugacy_cross (q i : K) (hi : i^2 = -1) :
    oldN (num q i) (den q i) i*newD q 1 i*(Wden q i)^2 =
      newN q 1 i*oldD (num q i) (den q i) i*(Wnum q i)^2 := by
  rw [oldN_transform q i hi, oldD_transform q i hi]
  unfold oldNAfter oldDAfter newN newD Wden Wnum
  linear_combination (commonCD i*((f12 q 1 i)^3*(f2 q 1 i)^6*(f9 q 1 i)^6*(f14 q 1 i)^1*(f15 q 1 i)^1*(f13 q 1 i)^1*(f7 q 1 i)^3*(f11 q 1 i)^3*(f16 q 1 i)^1*(f9 q 1 i)^14*(f10 q 1 i)^4*(f11 q 1 i)^7*((f1 q 1 i)^10*(f6 q 1 i)^5)^2))*(retained_constant i hi)

def oldScalar (q i : K) := oldN q 1 i/oldD q 1 i
def newScalar (q i : K) := newN q 1 i/newD q 1 i
def squareWitness (q i : K) := Wnum q i/Wden q i

theorem oldN_chart (x y i : K) (hy : y ≠ 0) : oldN (x/y) 1 i=oldN x y i/y^36 := by
  unfold oldN
  have hc_f0 : f0 (x/y) 1 i=f0 x y i/y^1 := by
    unfold f0
    field_simp
    <;> ring
  rw [hc_f0]
  have hc_f1 : f1 (x/y) 1 i=f1 x y i/y^1 := by
    unfold f1
    field_simp
    <;> ring
  rw [hc_f1]
  have hc_f2 : f2 (x/y) 1 i=f2 x y i/y^1 := by
    unfold f2
    field_simp
    <;> ring
  rw [hc_f2]
  have hc_f3 : f3 (x/y) 1 i=f3 x y i/y^2 := by
    unfold f3
    field_simp
    <;> ring
  rw [hc_f3]
  have hc_f4 : f4 (x/y) 1 i=f4 x y i/y^2 := by
    unfold f4
    field_simp
    <;> ring
  rw [hc_f4]
  have hc_f5 : f5 (x/y) 1 i=f5 x y i/y^2 := by
    unfold f5
    field_simp
    <;> ring
  rw [hc_f5]
  have hc_f6 : f6 (x/y) 1 i=f6 x y i/y^2 := by
    unfold f6
    field_simp
    <;> ring
  rw [hc_f6]
  have hc_f7 : f7 (x/y) 1 i=f7 x y i/y^2 := by
    unfold f7
    field_simp
    <;> ring
  rw [hc_f7]
  have hc_f8 : f8 (x/y) 1 i=f8 x y i/y^3 := by
    unfold f8
    field_simp
    <;> ring
  rw [hc_f8]
  field_simp
  <;> ring

theorem oldD_chart (x y i : K) (hy : y ≠ 0) : oldD (x/y) 1 i=oldD x y i/y^36 := by
  unfold oldD
  have hc_f9 : f9 (x/y) 1 i=f9 x y i/y^1 := by
    unfold f9
    field_simp
    <;> ring
  rw [hc_f9]
  have hc_f10 : f10 (x/y) 1 i=f10 x y i/y^2 := by
    unfold f10
    field_simp
    <;> ring
  rw [hc_f10]
  have hc_f11 : f11 (x/y) 1 i=f11 x y i/y^2 := by
    unfold f11
    field_simp
    <;> ring
  rw [hc_f11]
  field_simp
  <;> ring

theorem raw_conjugacy (q i : K) (hi : i^2 = -1)
    (hd : den q i ≠ 0) (hold : oldD (num q i) (den q i) i ≠ 0)
    (hnew : newD q 1 i ≠ 0) (hw : Wden q i ≠ 0) :
    oldScalar (T q i) i=newScalar q i*(squareWitness q i)^2 := by
  unfold oldScalar T
  rw [oldN_chart _ _ _ hd, oldD_chart _ _ _ hd]
  unfold newScalar squareWitness
  have hc := raw_conjugacy_cross q i hi
  field_simp
  linear_combination hc

theorem oldScalar_map {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (q i : K) : f (oldScalar q i)=oldScalar (f q) (f i) := by
  simp only [oldScalar, oldN, oldD, oldCN, commonCD, f0, f1, f2, f3,
    f4, f5, f6, f7, f8, f9, f10, f11, map_add, map_sub, map_mul,
    map_pow, map_div₀, map_neg, map_one, map_ofNat]

end ArithCoh.Parshin.GlobalConjugacy.RawScalar
