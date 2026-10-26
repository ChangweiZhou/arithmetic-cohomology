import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The finite-length cardinality step needed for the original
restricted canonical-section cokernel. In particular this does NOT treat a
mixed-characteristic thickening as a vector space over its residue field.
Every extension in its actual composition filtration is retained. -/
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Cardinality through an actual finite-length filtration. This works over
mixed-characteristic local rings, with no coefficient-field section. -/
theorem originalRestrictionLocalModule_card
    {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    Nat.card M = Nat.card (IsLocalRing.ResidueField R) ^ (Module.length R M).toNat := by
  induction h with
  | of_subsingleton =>
      simp only [Module.length_eq_zero, ENat.toNat_zero, pow_zero]
      exact Nat.card_unique
  | @of_simple_quotient M _ _ S hsimple hS ih =>
      obtain ⟨I, hI, ⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal
        (R := R) (M := M ⧸ S)).mp hsimple
      have hIeq : I = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hI
      have hcard : Nat.card (M ⧸ S) = Nat.card (IsLocalRing.ResidueField R) := by
        rw [Nat.card_congr e.toEquiv, hIeq]
        rfl
      have hquotlen : Module.length R (M ⧸ S) = 1 :=
        Module.length_eq_one_iff.mpr hsimple
      have hlen : Module.length R M = Module.length R S + 1 := by
        rw [Module.length_eq_add_of_exact S.subtype S.mkQ
          (Submodule.subtype_injective S) (Submodule.mkQ_surjective S)
          (LinearMap.exact_subtype_mkQ S), hquotlen]
      rw [Submodule.card_eq_card_quotient_mul_card S, ih, hcard, hlen,
        ENat.toNat_add (Module.length_ne_top_iff.mpr hS) (by simp),
        ENat.toNat_one, pow_succ]

/-- The weighted local logarithm is a length, not a residue-vector-space rank. -/
theorem originalRestrictionLocalModule_log_card
    {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    Real.log (Nat.card M : ℝ) =
      (Module.length R M).toNat * Real.log (Nat.card (IsLocalRing.ResidueField R) : ℝ) := by
  rw [originalRestrictionLocalModule_card h, Nat.cast_pow, Real.log_pow]

/-- A global finite-length module keeps the actual maximal residue factors.
The list is an output of its filtration, not a supplied multiplicity formula. -/
theorem originalRestrictionModule_residue_factors
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) :
    ∃ l : List (MaximalSpectrum R),
      Nat.card M = (l.map fun p => Nat.card (R ⧸ p.asIdeal)).prod := by
  induction h with
  | of_subsingleton =>
      refine ⟨[], ?_⟩
      simpa only [List.map_nil, List.prod_nil] using
        (Nat.card_unique : Nat.card _ = 1)
  | @of_simple_quotient M _ _ S hsimple hS ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨I, hI, ⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal
        (R := R) (M := M ⧸ S)).mp hsimple
      refine ⟨⟨I, hI⟩ :: l, ?_⟩
      rw [Submodule.card_eq_card_quotient_mul_card S, hl, Nat.card_congr e.toEquiv]
      simp only [List.map_cons, List.prod_cons]
      exact mul_comm _ _

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionLocalModule_card
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionLocalModule_card
#check @ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionLocalModule_log_card
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionLocalModule_log_card
#check @ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionModule_residue_factors
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionModule_residue_factors
