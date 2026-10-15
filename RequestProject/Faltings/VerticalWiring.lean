import RequestProject.Faltings.RRVariation
import RequestProject.Lattice.VerticalHodge

/-!
# Faltings 1984, Theorem 4(a,b): wiring the vertical sign to Lattice/VerticalHodge

The top-level Hodge index theorem (`RRToHodgeIndex.lean`) takes
`hVertical : I.pair vertical vertical ≤ 0` as a hypothesis, where
`vertical : D` is an abstract divisor and `I : AdditiveIntersection D`.

The numerical sign is already proved in `Lattice/VerticalHodge.lean`:
`vertical_self_intersection_nonpos` shows that for a concrete intersection
matrix `M` with `M i j = n i j * ℓ` (off-diagonal, `ℓ = log Nv > 0`) and
zero row sums, `∑ i, ∑ j, c i * c j * M i j ≤ 0`.

This file wires them: given the geometric component data (fibre components
`E_i`, real coefficients `c_i`, and the fact that the abstract pairing
reproduces the numerical matrix), the abstract `I.pair vertical vertical`
equals the numerical sum, hence is nonpositive.

The remaining geometric obligation — producing the components `E_i` and
verifying their intersection numbers from an actual regular arithmetic
surface (Zariski's lemma, etc.) — is isolated in `VerticalComponentData`.
This is the "attaching the ACTUAL component intersections" step referenced
in `RRToHodgeIndex.lean`.
-/

set_option autoImplicit false
noncomputable section

open Finset
open ArithCoh

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D] [Module ℝ D]

/-- Geometric input for the vertical sign: a finite family of fibre
components whose abstract intersection numbers form a matrix satisfying
the Lattice/VerticalHodge hypotheses.

- `comp i`: the i-th fibre component divisor
- `n i j`: dual-graph edge count (symmetric)
- `ℓ`: log Nv > 0
- `hpair`: the abstract pairing on components reproduces the matrix
  `M i j = n i j * ℓ` off-diagonal, with zero row sums
  (i.e. `(F, E_i) = 0` for the full fibre `F`)

Producing this data from an actual regular arithmetic surface
(Zariski's lemma for the intersection numbers, the dual graph)
is the remaining geometric obligation. -/
structure VerticalComponentData (D : Type*) [AddCommGroup D] [Module ℝ D]
    (I : AdditiveIntersection D) where
  ι : Type*
  fintype : Fintype ι
  comp : ι → D
  n : ι → ι → ℕ
  ℓ : ℝ
  hℓ : 0 < ℓ
  hn : ∀ i j, n i j = n j i
  hpair_off : ∀ i j, i ≠ j →
    I.pair (comp i) (comp j) = (n i j : ℝ) * ℓ
  hrow : ∀ i, ∑ j, I.pair (comp i) (comp j) = 0
  -- The pairing is ℝ-bilinear (part of "actual intersection pairing")
  hsmul_left : ∀ (r : ℝ) (x y : D), I.pair (r • x) y = r * I.pair x y

namespace VerticalComponentData

variable {I : AdditiveIntersection D} (V : VerticalComponentData D I)

-- Matrix from the abstract pairing
private def mat (i j : V.ι) : ℝ := I.pair (V.comp i) (V.comp j)

private theorem mat_symm (i j : V.ι) : V.mat i j = V.mat j i := I.symm _ _

private theorem mat_off (i j : V.ι) (hij : i ≠ j) :
    V.mat i j = (V.n i j : ℝ) * V.ℓ := V.hpair_off i j hij

private theorem mat_row (i : V.ι) : ∑ j, V.mat i j = 0 := V.hrow i

/-- The abstract pairing on a real linear combination expands as the
numerical double sum. -/
theorem pair_vertical_eq_sum (c : V.ι → ℝ) :
    I.pair (∑ i, c i • V.comp i) (∑ j, c j • V.comp j) =
      ∑ i, ∑ j, c i * c j * V.mat i j := by
  -- Expand the left sum in the first argument
  have hexpand1 : ∀ (s : Finset V.ι),
      I.pair (∑ i ∈ s, c i • V.comp i) (∑ j, c j • V.comp j) =
        ∑ i ∈ s, c i * I.pair (V.comp i) (∑ j, c j • V.comp j) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [I.zero_left]
    | insert a s has ih =>
      rw [Finset.sum_insert has, I.add_left, ih]
      rw [V.hsmul_left]
      rw [Finset.sum_mul]
  -- Expand in the second argument
  have hexpand2 : ∀ (i : V.ι) (s : Finset V.ι),
      I.pair (V.comp i) (∑ j ∈ s, c j • V.comp j) =
        ∑ j ∈ s, c j * I.pair (V.comp i) (V.comp j) := by
    intro i s
    induction s using Finset.induction with
    | empty => simp [I.zero_right]
    | insert a s has ih =>
      rw [Finset.sum_insert has, I.add_right, ih]
      rw [V.hsmul_left (I := I) _ _ _ |>.trans ?_]
      · rw [Finset.sum_mul]
      · rw [I.symm]
  calc I.pair (∑ i, c i • V.comp i) (∑ j, c j • V.comp j)
      = ∑ i, c i * I.pair (V.comp i) (∑ j, c j • V.comp j) := hexpand1 Finset.univ
    _ = ∑ i, c i * (∑ j, c j * V.mat i j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hexpand2 i Finset.univ]
        apply Finset.sum_congr rfl
        intro j _
        rfl
    _ = ∑ i, ∑ j, c i * c j * V.mat i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- **Wiring theorem.** A vertical divisor presented as a real linear
combination of fibre components has nonpositive self-intersection,
by the Lattice/VerticalHodge numerical theorem. -/
theorem vertical_sign (c : V.ι → ℝ) :
    I.pair (∑ i, c i • V.comp i) (∑ i, c i • V.comp i) ≤ 0 := by
  rw [V.pair_vertical_eq_sum c]
  -- Apply the Lattice theorem
  have h := ArithCoh.vertical_self_intersection_nonpos
    (M := V.mat) (n := V.n) (hℓ := V.hℓ)
    (hn := V.hn) (hoff := V.mat_off) (hrow := V.mat_row) (c := c)
  exact h.1

end VerticalComponentData

end ArithCoh.Faltings
