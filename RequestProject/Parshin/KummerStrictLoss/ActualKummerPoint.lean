import RequestProject.Parshin.KummerStrictLoss.RationalIdentities
import RequestProject.Parshin.CycleGeometry.ActualSections
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ArithCoh.Parshin.KummerStrictLoss.Point
open Algebra
variable {F : Type*} [Field F] [CharZero F]
def E : WeierstrassCurve F := ⟨0,0,0,9,0⟩
def xCoordinate : (E (F:=F)).toAffine.Point → Option F
  | .zero => none
  | @WeierstrassCurve.Affine.Point.some _ _ _ x _ _ => some x
theorem E_discriminant : (E (F:=F)).Δ= -(2:F)^6*3^6 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
theorem E_smooth : (E (F:=F)).Δ ≠ 0 := by rw [E_discriminant]; norm_num

theorem actual_double_abscissa [DecidableEq F] (x y : F)
    (h : (E (F:=F)).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    xCoordinate ((2:ℕ) • (.some h : (E (F:=F)).toAffine.Point))=
      some ((x^2-9)^2/(4*x*(x^2+9))) := by
  have he : y^2=x^3+9*x := by
    simpa [E,WeierstrassCurve.Affine.equation_iff] using h.left
  have hprod : x*(x^2+9) ≠ 0 := by
    have hyy : y^2 ≠ 0 := pow_ne_zero _ hy
    convert hyy using 1
    rw [he]
    ring
  have hx : x ≠ 0 := (mul_ne_zero_iff.mp hprod).1
  have hs : x^2+9 ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  have hneg : y ≠ (E (F:=F)).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY,E,mul_zero,zero_mul,sub_zero] 
    intro hh
    apply hy
    linear_combination (1/2:F)*hh
  rw [two_nsmul,WeierstrassCurve.Affine.Point.add_self_of_Y_ne hneg]
  simp only [xCoordinate,Option.some.injEq]
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hneg]
  simp only [WeierstrassCurve.Affine.addX,WeierstrassCurve.Affine.negY,E,
    zero_mul,mul_zero,add_zero,sub_zero,sub_neg_eq_add]
  field_simp
  linear_combination -(36:F)*(x^2+3)^2*he

def untwistedPoint (z k κ : F) (hB : B z ≠ 0) (hA : A z ≠ 0)
    (hk : k^2=w z) (hκ : κ^2=3*A z) : (E (F:=F)).toAffine.Point :=
  .some ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero E_smooth).mp
    (by rw [WeierstrassCurve.Affine.equation_iff]; simpa [E] using untwisted_equation z k κ hB hA hk hκ))

theorem section_double_coordinate [DecidableEq F] (z k κ : F)
    (hz : z ≠ 0) (hA : A z ≠ 0) (hB : B z ≠ 0) (hC : C z ≠ 0)
    (hk : k^2=w z) (hκ : κ^2=3*A z) :
    xCoordinate ((2:ℕ) • untwistedPoint z k κ hB hA hk hκ)=some (xDouble z) := by
  have hkne : k ≠ 0 := by
    intro h
    have hw : w z ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz) hC) hB
    apply hw
    simpa [h] using hk.symm
  have hκne : κ ≠ 0 := by
    intro h
    have he := hκ
    rw [h,zero_pow (by decide)] at he
    apply hA
    linear_combination (-1/3:F)*he
  have hy : 108*k*B z/((3*A z)*κ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hkne) hB)
      (mul_ne_zero (mul_ne_zero (by norm_num) hA) hκne)
  unfold untwistedPoint
  rw [actual_double_abscissa _ _ _ hy,duplication_identity z hz hA hB hC]

namespace Actual
open CycleGeometry
abbrev L := SourceField.RMField
local instance : DecidableEq L := Classical.decEq L
def z : L := algebraMap SourceField.K L SourcePoints.z
def k : L := algebraMap SourceField.K L SourcePoints.k
def κ : L := ⟨0,1⟩
theorem z_ne : z ≠ 0 := by
  apply (algebraMap SourceField.K L).injective.ne
  apply (algebraMap SourceField.Base SourceField.K).injective.ne
  exact RatFunc.X_ne_zero
theorem B_ne : B z ≠ 0 := by
  have h := (algebraMap SourceField.K L).injective.ne (SourcePoints.source_nopole 16)
  simpa [B,z,map_pow,map_ofNat,map_add] using h
theorem A_ne : A z ≠ 0 := by
  have h := (algebraMap SourceField.K L).injective.ne (SourcePoints.source_nopole (-48))
  simpa [A,z,map_pow,map_intCast,map_ofNat,map_add,sub_eq_add_neg] using h
theorem C_ne : C z ≠ 0 := by
  have h := (algebraMap SourceField.K L).injective.ne (SourcePoints.source_nopole 144)
  simpa [C,z,map_pow,map_ofNat,map_add] using h
theorem source_relation : k^2=w z := by
  have h := congrArg (algebraMap SourceField.K L) SourcePoints.source_relation
  simpa [k,z,w,B,C,FocusedSectionsDenominator.Sections.source,
    map_div₀,map_pow,map_neg,map_mul,map_add,map_ofNat] using h
theorem κ_relation : κ^2=3*A z := by
  have hκ : κ^2=algebraMap SourceField.K L SourceField.etaK := by
    ext <;> simp [κ,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im]
  calc
    κ^2=algebraMap SourceField.K L SourceField.etaK := hκ
    _=algebraMap SourceField.K L (FocusedSectionsDenominator.Sections.eta SourcePoints.z) :=
      congrArg (algebraMap SourceField.K L) SourcePoints.eta_identification
    _=3*A z := by simp [FocusedSectionsDenominator.Sections.eta,A,z,map_pow,map_sub,map_mul,map_ofNat]
def P : (E (F:=L)).toAffine.Point := untwistedPoint z k κ B_ne A_ne source_relation κ_relation
theorem actual_source_double_coordinate : xCoordinate ((2:ℕ) • P)=some (xDouble z) := by
  classical
  exact section_double_coordinate z k κ z_ne A_ne B_ne C_ne source_relation κ_relation
end Actual
end ArithCoh.Parshin.KummerStrictLoss.Point
