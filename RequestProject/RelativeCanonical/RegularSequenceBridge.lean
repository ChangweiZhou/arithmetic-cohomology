module
public import RequestProject.RelativeCanonical.RegularRelations
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Data.List.OfFn

/-! Exact bridge from Mathlib's regular sequences to the coordinate-ideal
criterion used in the conormal basis proof. -/
@[expose] public section
noncomputable section
namespace ArithCoh.RelativeCanonical
variable {B : Type*} [CommRing B]

lemma ofList_ofFn_ideal {n : ℕ} (f : Fin n → B) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) := by
  change Ideal.span {x | x ∈ List.ofFn f} = Ideal.span (Set.range f)
  congr 1
  ext x
  exact List.mem_ofFn' f x

lemma ideal_smul_top_self (I : Ideal B) : (I • (⊤ : Submodule B B)) = I := by
  rw [Ideal.smul_top_eq_map]
  simp

/-- No alternate regularity assumption is introduced by the coordinate criterion. -/
theorem regularEquationFamily_of_isWeaklyRegular {n : ℕ} (f : Fin n → B)
    (hf : RingTheory.Sequence.IsWeaklyRegular B (List.ofFn f)) :
    RegularEquationFamily n f := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append,
      RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hf
    refine ⟨ih _ hf.1, ?_⟩
    have hh := hf.2
    rw [ideal_smul_top_self, ofList_ofFn_ideal] at hh
    exact (quotient_regular_iff _ _).mp hh

end ArithCoh.RelativeCanonical
