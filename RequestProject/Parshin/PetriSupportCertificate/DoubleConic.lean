import RequestProject.Parshin.PetriSupportCertificate.Algebra
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriSupportCertificate
open Polynomial
/-- Actual double-conic parameter ring, primitive weighted-Petri ideal (a). -/
def parameterPetriIdeal : Ideal ℚ[X] := Ideal.span {X}
def parameterBoundary : ℚ[X] := 1 - 4*X^4
lemma parameter_point_annihilates :
    ∀ f ∈ parameterPetriIdeal, Polynomial.eval 0 f = 0 := by
  intro f hf
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hf
  rw [hg]
  simp
lemma parameter_boundary_value : Polynomial.eval 0 parameterBoundary = 1 := by
  simp [parameterBoundary]
theorem double_conic_no_power_certificate (n : ℕ) :
    parameterBoundary^n ∉ parameterPetriIdeal := by
  apply no_power_certificate (Polynomial.evalRingHom (0 : ℚ)) parameterPetriIdeal
  · exact parameter_point_annihilates
  · change IsUnit (Polynomial.eval 0 parameterBoundary)
    rw [parameter_boundary_value]
    exact isUnit_one

theorem double_conic_no_radical_certificate :
    parameterBoundary ∉ parameterPetriIdeal.radical := by
  rintro ⟨n, hn⟩
  exact double_conic_no_power_certificate n hn

/-- Integral homogeneous identity: no denominator is cleared. -/
theorem homogeneous_boundary_certificate {R : Type*} [CommRing R] (u v : R) :
    v^4 = 4*u^3*u - (4*u^4-v^4) := by ring

/-- On the actual affine parameter ring the two divisors never meet. -/
theorem parameter_joint_ideal_top :
    parameterPetriIdeal ⊔ Ideal.span {parameterBoundary} = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have ha : (X : ℚ[X]) ∈ parameterPetriIdeal ⊔ Ideal.span {parameterBoundary} :=
    Ideal.mem_sup_left (Ideal.subset_span (by simp))
  have hb : parameterBoundary ∈ parameterPetriIdeal ⊔ Ideal.span {parameterBoundary} :=
    Ideal.mem_sup_right (Ideal.subset_span (by simp))
  have h := Ideal.add_mem _ hb (Ideal.mul_mem_left _ (4*X^3) ha)
  convert h using 1
  unfold parameterBoundary
  ring

/-- Over a field, simultaneous homogeneous vanishing forces the excluded vertex. -/
theorem homogeneous_common_zero {K : Type*} [Field K] (u v : K)
    (hu : u = 0) (hd : 4*u^4-v^4 = 0) : v = 0 := by
  have hv : v^4 = 0 := by simpa [hu] using (sub_eq_zero.mp hd).symm
  exact eq_zero_of_pow_eq_zero hv

/-- Coordinate-norm bound of a concrete relation. Coefficient costs are retained. -/
theorem certificate_norm_bound {ι : Type*} (s : Finset ι)
    (c m : ι → ℂ) (b : ℂ) (n : ℕ)
    (h : b^n = ∑ i ∈ s, c i*m i) :
    ‖b‖^n ≤ ∑ i ∈ s, ‖c i‖ * ‖m i‖ := by
  rw [← norm_pow, h]
  calc
    ‖∑ i ∈ s, c i*m i‖ ≤ ∑ i ∈ s, ‖c i*m i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖c i‖*‖m i‖ := by simp only [norm_mul]
end ArithCoh.Parshin.PetriSupportCertificate
