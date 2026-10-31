module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Faltings 1984 p.424 closing remark: a concrete finite-field contrast

Theorem 9(b) says that under its arithmetic-surface hypotheses the
low-relative-residue-degree lifting divisors have ZERO height-Dirichlet
density. Faltings remarks that this differs from finite-field curves.

For the quadratic finite-field cover of rational curves
  P¹ -> P¹,  t |-> t²
over any finite field F, the number of affine F-rational TARGET points
with an F-rational lift is AT LEAST HALF of all target points:

  2 * #{x² : x in F} >= #F.

This is a genuine elementary finite-field point-counting contrast.
It is NOT (and must not be sold as) the full Chebotarev asymptotic for
closed points of varying degree, which is the correct precise analog
for fixed finite fields; nor does it prove the number-field comparison.
The formal claim uses only a finite field and the exact two-root
bound for x² = y, then double-counts fibres. No Chebotarev, Hodge,
or density claim is assumed.

The printed closing remark remains PARTIAL until the corresponding
closed-point density comparison (and number-field version) is formalized.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace ArithCoh.Faltings.Calculus

variable {F : Type*} [Field F] [Fintype F]

private theorem square_fibre_at_most_two (y : F) :
    ((Finset.univ : Finset F).filter (fun x => x*x = y)).card ≤ 2 := by
  classical
  by_cases hy : ∃ z : F, z*z = y
  · obtain ⟨z, hz⟩ := hy
    have hsubset :
        ((Finset.univ : Finset F).filter (fun x => x*x = y)) ⊆
          ({z, -z} : Finset F) := by
      intro x hx
      have hsq : x*x = y := (Finset.mem_filter.mp hx).2
      have hfactor : (x-z)*(x+z) = 0 := by
        calc
          (x-z)*(x+z) = x*x-z*z := by ring
          _ = 0 := by rw [hsq, hz]; ring
      rcases mul_eq_zero.mp hfactor with hxz | hxneg
      · have hxEq : x = z := sub_eq_zero.mp hxz
        simp [hxEq]
      · have hxEq : x = -z := by
          calc
            x = (x+z)-z := by ring
            _ = -z := by rw [hxneg]; ring
        simp [hxEq]
    exact (Finset.card_le_card hsubset).trans Finset.card_le_two
  · have hEmpty :
        ((Finset.univ : Finset F).filter (fun x => x*x=y)) = ∅ := by
      apply Finset.ext
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hx
      exact hy ⟨x,hx⟩
    simp [hEmpty]

/-- Point count for the quadratic cover, for every finite field,
including arbitrary finite extensions F_{q^n}.  The statement is a
point-count inequality for F-rational fibres, not yet a divisor density
at fixed q over all degrees. -/
theorem finite_field_square_cover_positive_point_fraction :
    Fintype.card F ≤
      2 * ((Finset.univ : Finset F).image (fun x : F => x*x)).card := by
  classical
  let S : Finset F := (Finset.univ : Finset F).image (fun x => x*x)
  have hAll : ((Finset.univ : Finset F).filter
      (fun x => x*x ∈ S)) = Finset.univ := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hCount :
      (∑ y ∈ S, ((Finset.univ : Finset F).filter
        (fun x => x*x = y)).card) = Fintype.card F := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset F) S (fun x : F => x*x)
    rw [hAll] at h
    simpa using h
  have hTwoBound :
      (∑ y ∈ S, ((Finset.univ : Finset F).filter
        (fun x => x*x = y)).card) ≤ ∑ _y ∈ S, (2 : ℕ) := by
    exact Finset.sum_le_sum (fun y _ => square_fibre_at_most_two y)
  have hS : (∑ _y ∈ S, (2 : ℕ)) = 2 * S.card := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  change Fintype.card F ≤ 2 * S.card
  calc
    Fintype.card F = ∑ y ∈ S, ((Finset.univ : Finset F).filter
        (fun x => x*x = y)).card := hCount.symm
    _ ≤ ∑ _y ∈ S, (2 : ℕ) := hTwoBound
    _ = 2 * S.card := hS

end ArithCoh.Faltings.Calculus
