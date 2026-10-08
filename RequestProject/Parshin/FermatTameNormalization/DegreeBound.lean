module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

section RootFields
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem kummer_element_integral {n : ℕ} (hn : 0 < n) (t : K) (x : L)
    (hx : x ^ n = algebraMap K L t) : IsIntegral K x := by
  apply IsIntegral.of_pow hn
  rw [hx]
  exact isIntegral_algebraMap

/-- A root of the actual degree-n polynomial generates a field of degree
at most n. No irreducibility or field-degree bound is an input. -/
theorem kummer_root_field_degree {n : ℕ} (hn : 0 < n) (t : K) (x : L)
    (hx : x ^ n = algebraMap K L t) :
    Module.finrank K (IntermediateField.adjoin K {x}) ≤ n := by
  have hi := kummer_element_integral hn t x hx
  rw [IntermediateField.adjoin.finrank hi]
  have hm : (Polynomial.X ^ n - Polynomial.C t : Polynomial K).Monic :=
    Polynomial.monic_X_pow_sub_C t hn.ne'
  have hz : Polynomial.aeval x (Polynomial.X ^ n - Polynomial.C t) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hx, sub_self]
  have hd := Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hz) hm.ne_zero
  simpa only [Polynomial.natDegree_X_pow_sub_C] using hd

theorem fermat_root_field_finite {n : ℕ} (hn : 0 < n) (t : K) (x y : L)
    (hx : x ^ n = algebraMap K L t) (hy : y ^ n = algebraMap K L (1 - t)) :
    FiniteDimensional K (IntermediateField.adjoin K {x, y}) :=
  IntermediateField.finiteDimensional_adjoin_pair
    (kummer_element_integral hn t x hx) (kummer_element_integral hn (1 - t) y hy)

/-- The actual compositum K(x,y) has degree at most n squared. This is not
inferred from the cardinality of a geometric fiber. -/
theorem fermat_root_field_degree {n : ℕ} (hn : 0 < n) (t : K) (x y : L)
    (hx : x ^ n = algebraMap K L t) (hy : y ^ n = algebraMap K L (1 - t)) :
    Module.finrank K (IntermediateField.adjoin K {x, y}) ≤ n ^ 2 := by
  have hxdeg := kummer_root_field_degree hn t x hx
  have hydeg := kummer_root_field_degree hn (1 - t) y hy
  have hsup := IntermediateField.finrank_sup_le
    (IntermediateField.adjoin K {x}) (IntermediateField.adjoin K {y})
  rw [← Set.singleton_union, IntermediateField.adjoin_union]
  exact hsup.trans (by simpa [pow_two] using Nat.mul_le_mul hxdeg hydeg)

/-- Roots over an algebraically closed extension produce an actual affine
Fermat lift and its finite generated field with the proved degree bound. -/
theorem exists_bounded_degree_fermat_lift [IsAlgClosed L] {n : ℕ} (hn : 0 < n) (t : K) :
    ∃ x y : L,
      x ^ n = algebraMap K L t ∧ y ^ n = algebraMap K L (1 - t) ∧
      x ^ n + y ^ n = 1 ∧
      FiniteDimensional K (IntermediateField.adjoin K {x, y}) ∧
      Module.finrank K (IntermediateField.adjoin K {x, y}) ≤ n ^ 2 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L t) hn
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L (1 - t)) hn
  refine ⟨x, y, hx, hy, ?_, fermat_root_field_finite hn t x y hx hy,
    fermat_root_field_degree hn t x y hx hy⟩
  rw [hx, hy, map_sub, map_one]
  ring

end RootFields
end ArithCoh.Parshin.FermatTameNormalization
