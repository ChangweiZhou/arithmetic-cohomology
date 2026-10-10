module

public import RequestProject.Archimedean.WentworthMixedInfiniteDomain

set_option autoImplicit false

/-!
# Contractivity of the ACTUAL mixed-mode infinite harmonic inverse

The Green-positive two-mode inverse is contractive by the already
checked finite Galerkin theorem. The infinite diagonal tail is
contractive by the previously checked Fourier graph-domain theorem.
We combine these estimates in the correct ℓ² sum, separating exactly
the first three coordinates (constant + two coupled frequencies)
from the remaining infinite tail.

There is no assumption that the mixed-mode inverse is contractive:
that property is derived from the two exact constructions.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthMixed

open ArithCoh.Archimedean.WentworthFourierDomain

/-- The finite prefix (constant and two coupled Fourier modes)
inherits the genuine Galerkin contraction, despite possible growth
of an individual coupled coordinate. -/
theorem mixedBackward_prefix_energy_le
    (t : ℝ) (ht : 0 ≤ t) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.range 3, (mixedBackward t ht g n)^2) ≤
      ∑ n ∈ Finset.range 3, (g n)^2 := by
  have hb := blockInverse_energy_le t ht (blockOf g)
  rw [Fin.sum_univ_two] at hb
  have h := add_le_add_left hb ((g 0)^2)
  simpa [Finset.sum_range_succ, mixedBackward, blockOf, add_assoc] using h

/-- Pointwise domination holds on the INFINITE unaffected tail. -/
theorem mixedBackward_tail_square_le (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (n : ℕ) :
    (mixedBackward t ht g (n+3))^2 ≤ (g (n+3))^2 := by
  rw [mixedBackward_tail]
  exact outward_square_le t ht g (n+3)

/-- Absolute summability of both tail energy series is not
postulated: it follows from the already proved global ℓ² bounds. -/
theorem mixedBackward_tail_energy_le (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (hg : SquareSummable g) :
    (∑' n : ℕ, (mixedBackward t ht g (n+3))^2) ≤
      ∑' n : ℕ, (g (n+3))^2 := by
  have hB : Summable (fun n : ℕ =>
      (mixedBackward t ht g (n+3))^2) :=
    (summable_nat_add_iff 3).mpr
      (mixedBackward_squareSummable t ht g hg)
  have hG : Summable (fun n : ℕ => (g (n+3))^2) :=
    (summable_nat_add_iff 3).mpr hg
  exact hB.tsum_le_tsum (mixedBackward_tail_square_le t ht g) hG

/-- Total contractivity on the full infinite square-summable space,
including the conserved zero Fourier mode AND the coupled non-diagonal
finite block. This is a strictly stronger model than the previously
merged diagonal case. -/
theorem mixedBackward_energy_le (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (hg : SquareSummable g) :
    (∑' n : ℕ, (mixedBackward t ht g n)^2) ≤
      ∑' n : ℕ, (g n)^2 := by
  have hB := mixedBackward_squareSummable t ht g hg
  have hPrefix := mixedBackward_prefix_energy_le t ht g
  have hTail := mixedBackward_tail_energy_le t ht g hg
  calc
    (∑' n : ℕ, (mixedBackward t ht g n)^2) =
        (∑ n ∈ Finset.range 3, (mixedBackward t ht g n)^2) +
          ∑' n : ℕ, (mixedBackward t ht g (n+3))^2 := by
            exact (hB.sum_add_tsum_nat_add 3).symm
    _ ≤ (∑ n ∈ Finset.range 3, (g n)^2) +
          ∑' n : ℕ, (g (n+3))^2 :=
            add_le_add hPrefix hTail
    _ = ∑' n : ℕ, (g n)^2 := hg.sum_add_tsum_nat_add 3

/-- Total inverse of the newly constructed mixed graph-domain
equivalence has operator norm at most one in squared energy. -/
theorem mixedDomainEquiv_inverse_energy_le
    (t : ℝ) (ht : 0 ≤ t) (g : FourierL2) :
    (∑' n : ℕ, ((mixedDomainEquiv t ht).symm g).val n ^ 2) ≤
      ∑' n : ℕ, (g.val n)^2 :=
  mixedBackward_energy_le t ht g.val g.property

/-- The graph domain lies inside ordinary square-summable inputs,
deduced from the *actual* mixed inverse and contractivity. -/
theorem mixedDomain_squareSummable
    (t : ℝ) (ht : 0 ≤ t) (f : ℕ → ℝ)
    (hf : MixedDomain t f) :
    SquareSummable f := by
  have h := mixedBackward_squareSummable t ht (mixedForward t f) hf
  simpa only [mixedBackward_forward] using h

end ArithCoh.Archimedean.WentworthMixed

end
