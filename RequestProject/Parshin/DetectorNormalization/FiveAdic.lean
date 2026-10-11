import RequestProject.Parshin.ArithmeticWeierstrassContact.Cokernel
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The rational example with branch points 0,...,5 does not satisfy integral
branch separation at 5. Its comparison polynomial is integral but not a unit.
This is not claimed as a counterexample with good reduction at 5. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DetectorNormalization
open PowerSeries
open ArithmeticWeierstrassContact PicardDirectDeligneSection

def fourUnit : Z5ˣ := denominatorUnit 4 (by norm_num)
lemma fourUnit_value : (fourUnit : Z5) = 4 := by
  exact denominatorUnit_value _ _

def exampleIntegralRatio : PowerSeries Z5 :=
  C (-((fourUnit⁻¹ : Z5ˣ) : Z5)) *
    (X^2-C 3) * (X^2-C 4) * (X^2-C 5)

/-- This is the cancelled coordinate comparison, not an integral Wronskian
basis. The latter would invert the nonunit branch difference 0-5. -/
theorem exampleIntegralRatio_constant : constantCoeff exampleIntegralRatio = 15 := by
  simp [exampleIntegralRatio]
  have hi : (4 : Z5) * ((fourUnit⁻¹ : Z5ˣ) : Z5) = 1 := by
    rw [←fourUnit_value]
    simp
  linear_combination 15*hi

theorem fifteen_not_unit : ¬IsUnit (15 : Z5) := by
  apply PadicInt.not_isUnit_iff.mpr
  apply (PadicInt.norm_lt_one_iff_dvd (p := 5) _).mpr
  exact ⟨3, by norm_num⟩

theorem exampleIntegralRatio_not_unit : ¬IsUnit exampleIntegralRatio := by
  rw [PowerSeries.isUnit_iff_constantCoeff,exampleIntegralRatio_constant]
  exact fifteen_not_unit

theorem fifteen_exact_order : Ring.ord Z5 (15 : Z5) = 1 := by
  have hu := integer_unit 3 (by norm_num)
  have he : (15 : Z5) = (hu.unit : Z5) * 5 := by
    rw [hu.unit_spec]
    norm_num
  rw [he,order_unit_mul,five_order]

/-- The same constant is a unit in the coefficient field. -/
theorem fifteen_field_vs_integral : IsUnit (15 : ℚ) ∧ ¬IsUnit (15 : Z5) := by
  exact ⟨by norm_num, fifteen_not_unit⟩

def sexticReduction : Polynomial (ZMod 5) :=
  Polynomial.X * (Polynomial.X-1) * (Polynomial.X-2) * (Polynomial.X-3) *
    (Polynomial.X-4) * (Polynomial.X-5)

theorem sexticReduction_factorization :
    sexticReduction = Polynomial.X^2 * (Polynomial.X-1) * (Polynomial.X-2) *
      (Polynomial.X-3) * (Polynomial.X-4) := by
  have h5 : (5 : Polynomial (ZMod 5)) = 0 := by
    change Polynomial.C (5 : ZMod 5) = 0
    have hz : (5 : ZMod 5) = 0 := by decide
    rw [hz]
    simp
  unfold sexticReduction
  rw [h5]
  ring

/-- The branch polynomial itself has a repeated root in the residue field. -/
theorem sexticReduction_repeated_root :
    sexticReduction.eval 0 = 0 ∧ sexticReduction.derivative.eval 0 = 0 := by
  rw [sexticReduction_factorization]
  norm_num [Polynomial.derivative_mul,Polynomial.derivative_pow]

end ArithCoh.Parshin.DetectorNormalization
