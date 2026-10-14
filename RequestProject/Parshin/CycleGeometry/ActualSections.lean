import RequestProject.Parshin.CycleGeometry.ActualSourceField
import RequestProject.Parshin.CycleGeometry.QuadraticPointDescent
import RequestProject.Parshin.FocusedSectionsDenominator.EllipticSections
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ArithCoh.Parshin.CycleGeometry.SourcePoints
open SourceField
open FocusedSectionsDenominator
open Polynomial

def z : K := algebraMap Base K (RatFunc.X : Base)
def k : K := ⟨0,1⟩

theorem base_nopole (c : ℤ) : (RatFunc.X : Base)^2+c ≠ 0 := by
  have hd : (X^2+C (c:ℚ) : ℚ[X]).natDegree=2 := by compute_degree!
  have hp : (X^2+C (c:ℚ) : ℚ[X]) ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  have h := (IsFractionRing.injective ℚ[X] Base).ne hp
  simpa [map_ofNat,map_intCast,RatFunc.algebraMap_X,RatFunc.algebraMap_C] using h

theorem source_nopole (c : ℤ) : z^2+c ≠ 0 := by
  have h := (algebraMap Base K).injective.ne (base_nopole c)
  simpa [z,map_ofNat,map_intCast] using h

theorem k_square : k^2=algebraMap Base K w := by
  ext <;> simp [k,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im]

theorem w_formula : w= -(RatFunc.X : Base)*((RatFunc.X : Base)^2+144)/((RatFunc.X : Base)^2+16) := by
  unfold w numerator denominator
  simp [map_ofNat,RatFunc.algebraMap_X]
  ring

theorem source_relation : k^2=Sections.source z := by
  calc
    k^2=algebraMap Base K w := k_square
    _=algebraMap Base K (-(RatFunc.X:Base)*((RatFunc.X:Base)^2+144)/((RatFunc.X:Base)^2+16)) := congrArg (algebraMap Base K) w_formula
    _=Sections.source z := by simp [Sections.source,z,map_ofNat,map_div₀]

theorem eta_identification : etaK=Sections.eta z := by
  have hb : eta=3*((RatFunc.X : Base)^2-48) := by
    simp only [SourceField.eta,SourceField.etaPolynomial,map_mul,map_sub,map_pow,map_ofNat,RatFunc.algebraMap_X]
    ring
  change algebraMap Base K eta=Sections.eta z
  rw [hb]
  simp [Sections.eta,z,map_ofNat]

def R1 : (Sections.curve z).toAffine.Point := Sections.R1 z k
  (by simpa using source_nopole 16) (by simpa only [Int.cast_neg,Int.cast_ofNat,sub_eq_add_neg] using source_nopole (-48)) source_relation

def R2 : (Sections.curve z).toAffine.Point := Sections.R2 z k
  (by simpa using source_nopole 16) (by simpa using source_nopole 48)
  (by simpa only [Int.cast_neg,Int.cast_ofNat,sub_eq_add_neg] using source_nopole (-48)) source_relation

theorem source_twist_is_actual : Sections.curve z=Descent.twist etaK := by
  unfold Sections.curve Descent.twist
  rw [eta_identification]

theorem etaK_ne : etaK ≠ 0 := by
  intro h
  apply eta_source_nonsquare 0
  simpa [h]

/-- Actual source-field descent, with both nonsquare field obligations proved,
not supplied as abstract extra hypotheses. The anti-invariance of the actual
cycle's point remains a separate geometric assertion. -/
def descendActual (x y : RMField) (hx : star x=x) (hy : star y= -y)
    (he : y^2=x^3+9*x) : (Descent.twist etaK).toAffine.Point :=
  Descent.descendedPoint etaK etaK_ne x y hx hy he
end ArithCoh.Parshin.CycleGeometry.SourcePoints
