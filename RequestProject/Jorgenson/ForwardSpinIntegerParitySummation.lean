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

Originally an uncompiled source candidate; repaired and checked 2026-10-14
(explicit inverse function, missing complex-number import).
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Inverse of the parity splitting: `inl m ↦ 2m`, `inr m ↦ 2m+1`. -/
def integerParityInv : Sum ℤ ℤ → ℤ
  | .inl m => 2 * m
  | .inr m => 2 * m + 1

/-- An actual BIJECTION of all integers, including negative ones,
with their uniquely represented even or odd half-indices. -/
def integerParityEquiv : ℤ ≃ Sum ℤ ℤ where
  toFun r :=
    if r % 2 = 0 then Sum.inl (r / 2) else Sum.inr (r / 2)
  invFun := integerParityInv
  left_inv := by
    intro r
    by_cases h : r % 2 = 0
    · simp only [h, if_true, integerParityInv]
      omega
    · simp only [h, if_false, integerParityInv]
      omega
  right_inv := by
    intro s
    cases s with
    | inl m =>
      have he : (2 * m) % 2 = 0 := by omega
      have hd : (2 * m) / 2 = m := by omega
      simp only [integerParityInv, he, if_true, hd]
    | inr m =>
      have he : ¬ (2 * m + 1) % 2 = 0 := by omega
      have hd : (2 * m + 1) / 2 = m := by omega
      simp only [integerParityInv, he, if_false, hd]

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
  let g : Sum ℤ ℤ → ℂ := fun s => f (integerParityEquiv.symm s)
  have he : Summable (g ∘ Sum.inl) :=
    hf.comp_injective (i := fun m : ℤ => 2 * m)
      (fun m n (h : 2 * m = 2 * n) => by omega)
  have ho : Summable (g ∘ Sum.inr) :=
    hf.comp_injective (i := fun m : ℤ => 2 * m + 1)
      (fun m n (h : 2 * m + 1 = 2 * n + 1) => by omega)
  calc
    (∑' r : ℤ, f r) = ∑' s : Sum ℤ ℤ, g s :=
      (integerParityEquiv.symm.tsum_eq f).symm
    _ = (∑' m : ℤ, g (Sum.inl m)) + (∑' m : ℤ, g (Sum.inr m)) :=
      Summable.tsum_sum he ho
    _ = (∑' m : ℤ, f (2 * m)) + (∑' m : ℤ, f (2 * m + 1)) := rfl

end ArithCoh.Jorgenson.ForwardFlatTorus
