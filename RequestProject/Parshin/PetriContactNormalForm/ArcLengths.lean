import RequestProject.Parshin.PetriContactNormalForm.Cokernel
import RequestProject.Parshin.PetriContactNormalForm.ContactArcs
import Mathlib.RingTheory.SimpleModule.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriContactNormalForm
open PicardDirectDeligneSection
variable {k : Type*} [Field k]
lemma formal_parameter_length : Ring.ord (PowerSeries k) PowerSeries.X=1 := by
  unfold Ring.ord
  rw [← PowerSeries.maximalIdeal_eq_span_X]
  apply Module.length_eq_one_iff.mpr
  exact isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal _).out

lemma formal_parameter_power_length (n : ℕ) :
    Ring.ord (PowerSeries k) (PowerSeries.X^n)=n := by
  have hx : (PowerSeries.X : PowerSeries k) ∈ nonZeroDivisors (PowerSeries k) := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    have hc := congrArg (PowerSeries.coeff 1) h
    simpa using hc
  rw [order_power _ hx n, formal_parameter_length, mul_one]

/-- Actual finite cokernel length for every pair of positive contact and
smoothing orders. This concerns the constructed six-coordinate map;
transport to the geometric Petri map remains a separate theorem. -/
theorem arc_cokernel_length (n m : ℕ) (a : k) (ha : a≠0) :
    Module.length (PowerSeries k)
      (ContactCoordinates (PowerSeries k) ⧸ LinearMap.range
        (contactMul (PowerSeries.X^n) (PowerSeries.C a*PowerSeries.X^m))) =
      (2*n+m:ℕ) := by
  have hx : (PowerSeries.X : PowerSeries k) ∈ nonZeroDivisors (PowerSeries k) := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    have hc := congrArg (PowerSeries.coeff 1) h
    simpa using hc
  have hc : PowerSeries.C a ≠ (0:PowerSeries k) := by
    intro h
    apply ha
    simpa using congrArg PowerSeries.constantCoeff h
  have ht : PowerSeries.C a*PowerSeries.X^m ∈ nonZeroDivisors (PowerSeries k) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hc
      (pow_ne_zero m (mem_nonZeroDivisors_iff_ne_zero.mp hx)))
  rw [contact_cokernel_length _ _ (pow_mem hx n) ht, formal_parameter_power_length]
  obtain ⟨u,hu⟩ := (isUnit_iff_ne_zero.mpr ha).map PowerSeries.C
  rw [←hu,order_unit_mul,formal_parameter_power_length]
  simp
end ArithCoh.Parshin.PetriContactNormalForm
