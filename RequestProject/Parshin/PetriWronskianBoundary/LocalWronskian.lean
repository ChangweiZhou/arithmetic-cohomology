import RequestProject.Parshin.PetriWronskianBoundary.PrincipalParts
import Mathlib.RingTheory.PowerSeries.Derivative
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriWronskianBoundary
variable {R : Type*} [CommRing R]

/-- Wronskian of the coefficient functions of two local differential forms. -/
def formalWronskian (b c : PowerSeries R) : PowerSeries R :=
  b * PowerSeries.derivative R c - c * PowerSeries.derivative R b

theorem formalWronskian_constant (b c : PowerSeries R) :
    PowerSeries.coeff 0 (formalWronskian b c) = wronskian b c := by
  have hd (f : PowerSeries R) :
      PowerSeries.constantCoeff (PowerSeries.derivative R f)=PowerSeries.coeff 1 f := by
    simpa using PowerSeries.coeff_derivative f 0
  simp [formalWronskian, wronskian, hd]

/-- The ordinary hyperelliptic chart: e1=x e0 with x a local parameter. -/
theorem ordinaryWronskian (b : PowerSeries R) :
    formalWronskian b (PowerSeries.X*b) = b^2 := by
  simp [formalWronskian, Derivation.leibniz, smul_eq_mul]
  ring

/-- The simple branch chart: x=a+u²; the constant a cancels. -/
theorem branchWronskian (a : R) (b : PowerSeries R) :
    formalWronskian b ((PowerSeries.C a+PowerSeries.X^2)*b) =
      PowerSeries.C 2 * PowerSeries.X * b^2 := by
  have hC : PowerSeries.C (2:R) = (2:PowerSeries R) := map_ofNat _ 2
  simp [formalWronskian, Derivation.leibniz, smul_eq_mul, map_add, hC]
  ring

/-- Exact reduced branch vanishing is proved from the actual coefficients,
not inferred from the number of special-fibre nodes. -/
theorem branchWronskian_order_one [IsDomain R] (a : R) (b : PowerSeries R)
    (h2 : (2:R) ≠ 0) (hb : PowerSeries.coeff 0 b ≠ 0) :
    (PowerSeries.X : PowerSeries R) ∣ formalWronskian b ((PowerSeries.C a+PowerSeries.X^2)*b) ∧
    ¬(PowerSeries.X : PowerSeries R)^2 ∣ formalWronskian b ((PowerSeries.C a+PowerSeries.X^2)*b) := by
  rw [branchWronskian]
  constructor
  · refine ⟨PowerSeries.C 2*b^2, ?_⟩
    ring
  · intro h
    have hc := (PowerSeries.X_pow_dvd_iff.mp h) 1 (by decide)
    have hn : (2:R)*(PowerSeries.coeff 0 b)^2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 hb)
    apply hn
    simpa [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, pow_two] using hc

theorem ordinaryWronskian_nonzero [IsDomain R] (b : PowerSeries R)
    (hb : PowerSeries.coeff 0 b ≠ 0) :
    PowerSeries.coeff 0 (formalWronskian b (PowerSeries.X*b)) ≠ 0 := by
  rw [ordinaryWronskian]
  simpa using pow_ne_zero 2 hb
end ArithCoh.Parshin.PetriWronskianBoundary
