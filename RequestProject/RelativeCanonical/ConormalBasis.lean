module
public import RequestProject.RelativeCanonical.RegularRelations
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Basis.Defs

/-! The actual conormal basis theorem is reduced to the proved coefficient
relation property of a regular family. No conormal-basis assumption is introduced. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.RelativeCanonical
variable {B ι : Type*} [CommRing B] [Fintype ι]

abbrev familyIdeal (f : ι → B) : Ideal B := Ideal.span (Set.range f)

def familyEquation (f : ι → B) (j : ι) : familyIdeal f :=
  ⟨f j, Ideal.subset_span ⟨j, rfl⟩⟩

def familyClass (f : ι → B) (j : ι) : (familyIdeal f).Cotangent :=
  (familyIdeal f).toCotangent (familyEquation f j)

lemma idealSquare_repr (f : ι → B) {z : B} (hz : z ∈ (familyIdeal f)^2) :
    ∃ b : ι → B, (∀ j, b j ∈ familyIdeal f) ∧ (∑ j, b j*f j) = z := by
  classical
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hy
    have ha' : ∑ j, a j*f j = y := by simpa [smul_eq_mul] using ha
    refine ⟨fun j => x*a j, fun j => Ideal.mul_mem_right _ _ hx, ?_⟩
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ha']
  · intro x y hx hy
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨fun j => a j+b j, fun j => Ideal.add_mem _ (ha j) (hb j), ?_⟩
    simp_rw [add_mul, Finset.sum_add_distrib, hax, hby]

lemma familyClass_sum (f : ι → B) (a : ι → B) :
    (∑ j, (Ideal.Quotient.mk (familyIdeal f) (a j)) • familyClass f j) =
      (familyIdeal f).toCotangent (∑ j, a j • familyEquation f j) := by
  simp only [map_sum, map_smul, familyClass]
  rfl

/-- Linear independence is proved by cancelling a genuine relation modulo I². -/
theorem familyClass_linearIndependent (f : ι → B) (hf : RelationsInIdeal f) :
    LinearIndependent (B ⧸ familyIdeal f) (familyClass f) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  choose b hb using fun j => Ideal.Quotient.mk_surjective (a j)
  have hsum : (familyIdeal f).toCotangent (∑ j, b j • familyEquation f j) = 0 := by
    rw [← familyClass_sum]
    simpa only [hb] using ha
  have hsquare : (∑ j, b j*f j) ∈ (familyIdeal f)^2 := by
    have h := (Ideal.toCotangent_eq_zero _ _).mp hsum
    simpa [familyEquation, smul_eq_mul] using h
  obtain ⟨c, hc, hcb⟩ := idealSquare_repr f hsquare
  have hrel : (∑ j, (b j-c j)*f j) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hcb, sub_self]
  intro j
  have hj : b j ∈ familyIdeal f := by
    have hh := Ideal.add_mem (familyIdeal f) (hf _ hrel j) (hc j)
    simpa using hh
  rw [← hb j]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hj

/-- The equation classes generate the actual conormal module. -/
theorem familyClass_span (f : ι → B) :
    Submodule.span (B ⧸ familyIdeal f) (Set.range (familyClass f)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp x.property
  have heq : (∑ j, a j • familyEquation f j) = x := by
    apply Subtype.ext
    simpa [familyEquation, smul_eq_mul] using ha
  rw [← heq, ← familyClass_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

/-- A regular family furnishes a proved, equation-normalized conormal basis. -/
def regularConormalBasis {n : ℕ} (f : Fin n → B) (hf : RegularEquationFamily n f) :
    Module.Basis (Fin n) (B ⧸ familyIdeal f) (familyIdeal f).Cotangent :=
  Module.Basis.mk (familyClass_linearIndependent f (regularEquationFamily_relations f hf))
    (by rw [familyClass_span])

end ArithCoh.RelativeCanonical
