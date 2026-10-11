import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! Integral comparison of the genus-two dlog and Wronskian coordinate
expressions. Unit branch differences are checked in the coefficient ring,
not inferred from nonzero values in its fraction field. No relative Jacobian,
incidence ideal or geometric Hodge lattice is constructed here. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DetectorNormalization
open PowerSeries
variable {R : Type*} [CommRing R]

def constantUnit (a : Rˣ) : (PowerSeries R)ˣ :=
  Units.map (PowerSeries.C.toMonoidHom) a

def branchFactor (a : R) : PowerSeries R := C a + X^2

def branchFactorUnit (a : Rˣ) : (PowerSeries R)ˣ :=
  ((PowerSeries.isUnit_iff_constantCoeff (φ := branchFactor (a : R))).mpr (by simpa [branchFactor] using a.isUnit)).unit

lemma branchFactorUnit_value (a : Rˣ) :
    (branchFactorUnit a : PowerSeries R) = branchFactor (a : R) :=
  ((PowerSeries.isUnit_iff_constantCoeff (φ := branchFactor (a : R))).mpr (by simpa [branchFactor] using a.isUnit)).unit_spec

@[simp] lemma constantUnit_constant (a : Rˣ) :
    Units.map constantCoeff.toMonoidHom (constantUnit a) = a := by
  apply Units.ext
  simp [constantUnit]

@[simp] lemma branchFactorUnit_constant (a : Rˣ) :
    Units.map constantCoeff.toMonoidHom (branchFactorUnit a) = a := by
  apply Units.ext
  change constantCoeff (branchFactorUnit a : PowerSeries R) = (a : R)
  rw [branchFactorUnit_value]
  simp [branchFactor]

/-- For d_i=a0-ai and delta=ai-aj, these are the two actual normalized
formal coefficient units under the substitution x=a0+u². -/
def dlogUnit (two delta d1 d2 : Rˣ) : (PowerSeries R)ˣ :=
  constantUnit two * constantUnit delta * (branchFactorUnit d1 * branchFactorUnit d2)⁻¹

def wronskianUnit (two d1 d2 d3 d4 d5 : Rˣ) : (PowerSeries R)ˣ :=
  constantUnit two ^ 3 *
    (branchFactorUnit d1 * branchFactorUnit d2 * branchFactorUnit d3 *
      branchFactorUnit d4 * branchFactorUnit d5)⁻¹

def comparisonUnit (two delta d1 d2 d3 d4 d5 : Rˣ) : (PowerSeries R)ˣ :=
  dlogUnit two delta d1 d2 * (wronskianUnit two d1 d2 d3 d4 d5)⁻¹

/-- Explicit cancellation leaves a polynomial unit, not only an abstract
fraction-field comparison: delta/4 times the three remaining branch factors. -/
theorem comparison_factorization (two delta d1 d2 d3 d4 d5 : Rˣ) :
    comparisonUnit two delta d1 d2 d3 d4 d5 =
      constantUnit delta * (constantUnit two)⁻¹ ^ 2 *
        branchFactorUnit d3 * branchFactorUnit d4 * branchFactorUnit d5 := by
  simp [comparisonUnit,dlogUnit,wronskianUnit,mul_inv_rev,
    mul_assoc,mul_comm,mul_left_comm,pow_succ]

theorem comparison_value (two delta d1 d2 d3 d4 d5 : Rˣ) :
    (comparisonUnit two delta d1 d2 d3 d4 d5 : PowerSeries R) =
      C ((delta : R) * ((two⁻¹ : Rˣ) : R)^2) *
        branchFactor (d3 : R) * branchFactor (d4 : R) * branchFactor (d5 : R) := by
  rw [comparison_factorization]
  simp [constantUnit,branchFactorUnit_value,←map_mul,←map_pow]

theorem comparison_constant (two delta d1 d2 d3 d4 d5 : Rˣ) :
    constantCoeff (comparisonUnit two delta d1 d2 d3 d4 d5 : PowerSeries R) =
      (delta : R) * ((two⁻¹ : Rˣ) : R)^2 * (d3 : R) * (d4 : R) * (d5 : R) := by
  rw [comparison_value]
  simp [branchFactor]

/-- Cleared integral normalization identifies the coefficient with delta/4
when the chosen unit is the actual integer 2. -/
theorem comparison_constant_normalized (two delta d1 d2 d3 d4 d5 : Rˣ)
    (htwo : (two : R) = 2) :
    4 * constantCoeff (comparisonUnit two delta d1 d2 d3 d4 d5 : PowerSeries R) =
      (delta : R) * (d3 : R) * (d4 : R) * (d5 : R) := by
  rw [comparison_constant]
  have hi : (4 : R) * ((two⁻¹ : Rˣ) : R)^2 = 1 := by
    calc
      _ = ((two : R) * ((two⁻¹ : Rˣ) : R))^2 := by rw [htwo]; ring
      _ = 1 := by simp
  calc
    _ = ((delta : R) * (d3 : R) * (d4 : R) * (d5 : R)) *
        (4 * ((two⁻¹ : Rˣ) : R)^2) := by ring
    _ = _ := by rw [hi]; simp

/-- Integral unit equivalence of the two formal expressions. The missing
geometric identification is not made a field in an Input structure. -/
theorem integral_comparison (two delta d1 d2 d3 d4 d5 : Rˣ) :
    X * (dlogUnit two delta d1 d2 : PowerSeries R) =
      (comparisonUnit two delta d1 d2 d3 d4 d5 : PowerSeries R) *
        (X * (wronskianUnit two d1 d2 d3 d4 d5 : PowerSeries R)) := by
  simp only [comparisonUnit,Units.val_mul]
  calc
    _ = (dlogUnit two delta d1 d2 : PowerSeries R) * X := mul_comm _ _
    _ = (dlogUnit two delta d1 d2 : PowerSeries R) *
      (X * ((((wronskianUnit two d1 d2 d3 d4 d5)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) *
        (wronskianUnit two d1 d2 d3 d4 d5 : PowerSeries R))) := by simp
    _ = _ := by ring

end ArithCoh.Parshin.DetectorNormalization
