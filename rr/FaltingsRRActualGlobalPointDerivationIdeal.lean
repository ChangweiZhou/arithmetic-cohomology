import FaltingsRRActualGlobalPointDerivationCoordinate
import Mathlib.RingTheory.Ideal.Span

/-! A point derivation annihilates the entire equation ideal when it
annihilates its genuine generators. Both the function and its differential
are retained, as required for quotient descent at a point. -/
noncomputable section
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {k A F ι : Type*} [CommRing k] [CommRing A] [CommRing F]
  [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F]

/- Evaluation-zero and differential-zero propagate from equations to their
whole ideal, by the actual Leibniz rule. -/
omit [IsScalarTower k A F] in
theorem pointDerivation_zero_on_equation_ideal
    (d : Derivation k A F) (f : ι → A)
    (hf : ∀ i, algebraMap A F (f i) = 0) (hdf : ∀ i, d (f i) = 0)
    {x : A} (hx : x ∈ Ideal.span (Set.range f)) :
    algebraMap A F x = 0 ∧ d x = 0 := by
  change x ∈ Submodule.span A (Set.range f) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨hf i, hdf i⟩
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx.1, hy.1, hx.2, hy.2, add_zero, and_self]
  | smul r x _ hx =>
    simp only [smul_eq_mul, map_mul, hx.1, mul_zero, true_and, Derivation.leibniz,
      hx.2, zero_add, Algebra.smul_def]
    rw [zero_mul]

end ArithCoh.Jorgenson.OmegaAdjKaehler
