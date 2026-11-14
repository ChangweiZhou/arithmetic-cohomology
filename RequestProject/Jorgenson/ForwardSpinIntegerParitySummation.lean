module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# Exact integer parity splitting for the index-two elliptic spin covers

The original covering-torus Fourier frequency r ranges over ALL Z,
not a sum supplied by a free "cover decomposition" interface.

We construct the explicit bijection
   Z ≃ Z ⊕ Z
using Euclidean division by two, with inverse
   (left m) ↦ 2m, (right m) ↦ 2m+1.

Then a genuine absolutely summable integer series decomposes as
   Σ_(r∈Z) f(r) = Σ_(m∈Z) f(2m) + Σ_(m∈Z) f(2m+1).

In particular this handles NEGATIVE Fourier frequencies correctly.
The index-two covering construction can use this to identify its
even modes with the untwisted scalar spectrum and its odd modes
with the nontrivial half-characteristic spin spectrum.

Uncompiled source candidate. No CI, new branch, or Lake/Lean command.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- An actual BIJECTION of all integers, including negative ones,
with their uniquely represented even or odd half-indices. -/
def integerParityEquiv : ℤ ≃ Sum ℤ ℤ where
  toFun r :=
    if r % 2 = 0 then Sum.inl (r / 2) else Sum.inr (r / 2)
  invFun s :=
    match s with
    | .inl m => 2 * m
    | .inr m => 2 * m + 1
  left_inv := by
    intro r
    by_cases h : r % 2 = 0
    · simp only [h, ↓reduceIte]
      omega
    · simp only [h, ↓reduceIte]
      omega
  right_inv := by
    intro s
    cases s with
    | inl m =>
      change (if (2 * m) % 2 = 0
        then Sum.inl ((2 * m) / 2)
        else Sum.inr ((2 * m) / 2)) = Sum.inl m
      have he : (2 * m) % 2 = 0 := by omega
      have hd : (2 * m) / 2 = m := by omega
      simp only [he, if_true, hd]
    | inr m =>
      change (if (2 * m + 1) % 2 = 0
        then Sum.inl ((2 * m + 1) / 2)
        else Sum.inr ((2 * m + 1) / 2)) = Sum.inr m
      have he : (2 * m + 1) % 2 ≠ 0 := by omega
      have hd : (2 * m + 1) / 2 = m := by omega
      simp only [he, if_false, hd]

theorem integerParityEquiv_symm_inl (m : ℤ) :
    integerParityEquiv.symm (Sum.inl m) = 2 * m := rfl

theorem integerParityEquiv_symm_inr (m : ℤ) :
    integerParityEquiv.symm (Sum.inr m) = 2 * m + 1 := rfl

/-- The true infinite parity decomposition, with summability,
of a complex-valued Z-indexed series. The two-sided index matters
for the original Fourier spectrum. -/
theorem integer_tsum_even_add_odd
    (f : ℤ → ℂ) (hf : Summable f) :
    (∑' r : ℤ, f r) =
      (∑' m : ℤ, f (2 * m)) +
      (∑' m : ℤ, f (2 * m + 1)) := by
  have he : Summable (fun m : ℤ => f (2 * m)) :=
    hf.comp_injective (by
      intro m n h
      omega)
  have ho : Summable (fun m : ℤ => f (2 * m + 1)) :=
    hf.comp_injective (by
      intro m n h
      simp only at h
      omega)
  calc
    (∑' r : ℤ, f r) =
        ∑' s : Sum ℤ ℤ, f (integerParityEquiv.symm s) :=
      (integerParityEquiv.symm.tsum_eq f).symm
    _ = (∑' m : ℤ, f (2 * m)) +
        (∑' m : ℤ, f (2 * m + 1)) := by
      exact Summable.tsum_sum
        (f := fun s : Sum ℤ ℤ => f (integerParityEquiv.symm s)) he ho

end ArithCoh.Jorgenson.ForwardFlatTorus
