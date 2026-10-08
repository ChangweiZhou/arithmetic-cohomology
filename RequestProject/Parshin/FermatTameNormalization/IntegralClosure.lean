module

public import RequestProject.Parshin.FermatTameNormalization.Lattice
public import RequestProject.Parshin.FermatTameNormalization.IntegralCriterion
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! The maximality proof for the actual normalizing lattice. The generic
assembler takes component integrality preservation, which is separately proved
by actual cyclic projectors. It takes no integral-closure equality, maximality,
valuation criterion, or index as a premise. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatTameNormalization

section Maximality
variable {R F E : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]
  [CommRing E] [Nontrivial E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  {n m : ℕ} (hn : 0 < n) (a pi : R) (ha : IsUnit a) (hpi : Irreducible pi)
  (alpha : E)
  (halpha : alpha^n = algebraMap F E ((algebraMap R F a)*(algebraMap R F pi)^m))
  (b : Module.Basis (Fin n) F E) (hb : ∀ i, b i = alpha^i.val)

include hpi in
/-- The uniformizer remains nonzero in the actual fraction field. -/
theorem uniformizer_image_ne_zero : algebraMap R F pi ≠ 0 :=
  fun h => hpi.ne_zero ((IsFractionRing.injective R F) (by simpa using h))

include hn ha halpha hb in
/-- Each constructed normalizing basis vector is integral; this uses the
proved eigenterm criterion, not assumed integral-basis status. -/
theorem normalizing_basis_isIntegral (i : Fin n) :
    IsIntegral R (normalizingBasis b (algebraMap R F pi)
      (uniformizer_image_ne_zero (F := F) pi hpi)
      (fun j : Fin n => j.val*m/n) i) := by
  rw [normalizingBasis_apply, hb i, Algebra.smul_def]
  apply (scaled_term_integral_iff hn ha hpi halpha
    ((algebraMap R F pi)^(i.val*m/n))⁻¹ i.val).mpr
  refine ⟨1, ?_⟩
  simp [inv_mul_cancel₀ (pow_ne_zero _ (uniformizer_image_ne_zero (F := F) pi hpi))]

include hn ha halpha hb in
/-- All integral elements belong to the displayed R-span, and conversely.
The component-preservation premise is discharged by the actual tame cyclic
projectors at the concrete Kummer-algebra endpoint. -/
theorem integralClosure_eq_normalizingSpan_of_components
    (hcomponents : ∀ z : E, IsIntegral R z → ∀ i : Fin n,
      IsIntegral R (algebraMap F E (b.repr z i)*alpha^i.val)) :
    (integralClosure R E).toSubmodule =
      normalizingSpan (R := R) b (algebraMap R F pi)
        (uniformizer_image_ne_zero (F := F) pi hpi)
        (fun i : Fin n => i.val*m/n) := by
  apply le_antisymm
  · intro z hz
    apply (mem_normalizingSpan b (algebraMap R F pi)
      (uniformizer_image_ne_zero (F := F) pi hpi)
      (fun i : Fin n => i.val*m/n) z).mpr
    intro i
    have h := (scaled_term_integral_iff hn ha hpi halpha (b.repr z i) i.val).mp
      (hcomponents z hz i)
    simpa only [mul_comm] using h
  · change Submodule.span R (Set.range (normalizingBasis b (algebraMap R F pi)
      (uniformizer_image_ne_zero (F := F) pi hpi)
      (fun i : Fin n => i.val*m/n))) ≤ _
    apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    exact normalizing_basis_isIntegral hn a pi ha hpi alpha halpha b hb i

/-- An actual integral-closure R-basis, obtained only after maximality is proved. -/
def integralClosureBasis_of_components
    (hcomponents : ∀ z : E, IsIntegral R z → ∀ i : Fin n,
      IsIntegral R (algebraMap F E (b.repr z i)*alpha^i.val)) :
    Module.Basis (Fin n) R (integralClosure R E) :=
  (normalizingIntegralBasis (R := R) b (algebraMap R F pi)
    (uniformizer_image_ne_zero (F := F) pi hpi)
    (fun i : Fin n => i.val*m/n)).map
      (LinearEquiv.ofEq _ _
        (integralClosure_eq_normalizingSpan_of_components hn a pi ha hpi
          alpha halpha b hb hcomponents).symm)

theorem integralClosureBasis_of_components_apply
    (hcomponents : ∀ z : E, IsIntegral R z → ∀ i : Fin n,
      IsIntegral R (algebraMap F E (b.repr z i)*alpha^i.val)) (i : Fin n) :
    ((integralClosureBasis_of_components hn a pi ha hpi alpha halpha b hb hcomponents) i : E) =
      ((algebraMap R F pi)^(i.val*m/n))⁻¹ • alpha^i.val := by
  change ((normalizingIntegralBasis (R := R) b (algebraMap R F pi)
    (uniformizer_image_ne_zero (F := F) pi hpi)
    (fun i : Fin n => i.val*m/n)) i : E) = _
  rw [normalizingIntegralBasis_apply, hb]

end Maximality
end ArithCoh.Parshin.FermatTameNormalization
