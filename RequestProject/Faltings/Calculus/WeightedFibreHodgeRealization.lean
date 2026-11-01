import RequestProject.Faltings.Calculus.FibreProjection
import RequestProject.Faltings.Calculus.WeightedFibreHodge
import RequestProject.Faltings.IntersectionMatrixRadical
import Mathlib.Tactic

/-!
# Faltings 1984, Theorem 4(a): actual fibre-component pairing

The numerical Hodge-index theorems in `WeightedFibreHodge`
(`fibreIntersection_nonpos`, `fibreIntersection_zero_iff_multiple_of_full_fibre`)
are stated for an abstract symmetric matrix `M` with the fibre hypotheses.
This module attaches them to the ACTUAL fibre-component intersection numbers
of a regular arithmetic surface.

`WeightedZariskiFibreData` packages, for one (possibly non-reduced) fibre
`F_v = Σ a_i C_i`:
- the irreducible components `comp i` and their positive multiplicities `mult i`;
- the geometric facts `(C_i, F_v) = 0` (`fibre_orth`), distinct components
  meeting nonnegatively (`off_nonneg`), and dual-graph connectivity
  (`connected`) — these remain explicit named geometric inputs;
- the pairing symmetry is PROVED from `S.symm`.

Main results:
- `pair_vertical_eq`: the actual Arakelov self-pairing of
  `Σ u_i • C_i` equals the numerical `componentIntersection`;
- `actual_vertical_nonpos`: the attached Theorem 4(a) sign;
- `actual_vertical_zero_iff`: the attached equality case;
- `toZariski`: the weighted data produces the existing (reduced-form)
  `ZariskiFibreData` via the rescaled components `a_i • C_i`, so the
  orthogonal-projection machinery of `FibreProjection` applies directly.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings.Arithmetic

variable {X : Formal.ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {S : Formal.ArakelovSetup X Div}

/-- Zariski's lemma as geometric input for a possibly non-reduced fibre
`F_v = Σ mult i • comp i`. The numerical matrix is
`mat i j = S.pair (comp i) (comp j)`; `fibre_orth` is `(C_i, F_v) = 0`,
`off_nonneg` is nonnegativity of distinct component intersections, and
`connected` is dual-graph connectivity. Symmetry of `mat` is proved from
`S.symm`, not assumed. -/
structure WeightedZariskiFibreData (S : Formal.ArakelovSetup X Div) where
  ι : Type*
  fintype : Fintype ι
  decEq : DecidableEq ι
  comp : ι → Div
  mult : ι → ℝ
  mult_pos : ∀ i, 0 < mult i
  fibre_orth : ∀ i, ∑ j, S.pair (comp i) (comp j) * mult j = 0
  off_nonneg : ∀ i j, i ≠ j → 0 ≤ S.pair (comp i) (comp j)
  connected : ∀ i j, MatrixReachable (fun i j => S.pair (comp i) (comp j)) i j

attribute [instance] WeightedZariskiFibreData.fintype WeightedZariskiFibreData.decEq

variable (W : WeightedZariskiFibreData S)

/-- The actual component intersection matrix. -/
def WeightedZariskiFibreData.mat (i j : W.ι) : ℝ :=
  S.pair (W.comp i) (W.comp j)

/-- Symmetry of the actual intersection matrix, from the pairing. -/
theorem WeightedZariskiFibreData.mat_symm (i j : W.ι) :
    W.mat i j = W.mat j i :=
  S.symm _ _

/-- The full fibre divisor `F_v = Σ a_i C_i`. -/
def WeightedZariskiFibreData.fibreDiv : Div :=
  ∑ i : W.ι, W.mult i • W.comp i

/-- The pairing distributes over weighted component sums on the left. -/
theorem WeightedZariskiFibreData.pair_sum_left (s : Finset W.ι)
    (u : W.ι → ℝ) (E : Div) :
    S.pair (∑ i ∈ s, u i • W.comp i) E
      = ∑ i ∈ s, u i * S.pair (W.comp i) E := by
  induction s using Finset.induction with
  | empty => simp [S.toCalcPairing.pair_zero_left]
  | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, S.add_left, ih,
        S.smul_left]

/-- The pairing distributes over weighted component sums on the right. -/
theorem WeightedZariskiFibreData.pair_sum_right (D : Div)
    (s : Finset W.ι) (v : W.ι → ℝ) :
    S.pair D (∑ j ∈ s, v j • W.comp j)
      = ∑ j ∈ s, v j * S.pair D (W.comp j) := by
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      rw [S.symm]
      exact S.toCalcPairing.pair_zero_left D
  | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has,
        S.toCalcPairing.add_right, ih, S.toCalcPairing.smul_right]

/-- The actual Arakelov pairing of vertical divisors equals the numerical
`componentIntersection` of the actual matrix. This is the attachment. -/
theorem WeightedZariskiFibreData.pair_vertical_eq
    (u v : W.ι → ℝ) :
    S.pair (∑ i : W.ι, u i • W.comp i) (∑ j : W.ι, v j • W.comp j)
      = componentIntersection W.mat u v := by
  rw [W.pair_sum_left Finset.univ u]
  unfold componentIntersection WeightedZariskiFibreData.mat
  apply Finset.sum_congr rfl
  intro i _
  rw [W.pair_sum_right _ Finset.univ v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Theorem 4(a) attached to actual components: every vertical divisor
supported on this fibre has nonpositive self-intersection. -/
theorem WeightedZariskiFibreData.actual_vertical_nonpos
    (u : W.ι → ℝ) :
    S.pair (∑ i : W.ι, u i • W.comp i) (∑ i : W.ι, u i • W.comp i) ≤ 0 := by
  rw [W.pair_vertical_eq]
  exact fibreIntersection_nonpos W.mat W.mult u W.mult_pos
    W.mat_symm W.fibre_orth W.off_nonneg

/-- Theorem 4(a) equality case attached to actual components. -/
theorem WeightedZariskiFibreData.actual_vertical_zero_iff
    (u : W.ι → ℝ) [Nonempty W.ι] :
    S.pair (∑ i : W.ι, u i • W.comp i) (∑ i : W.ι, u i • W.comp i) = 0 ↔
      ∃ c : ℝ, ∀ i, u i = c * W.mult i := by
  rw [W.pair_vertical_eq]
  obtain ⟨base⟩ := inferInstanceAs (Nonempty W.ι)
  exact fibreIntersection_zero_iff_multiple_of_full_fibre W.mat W.mult u
    W.mult_pos W.mat_symm W.fibre_orth W.off_nonneg W.connected base

/-- The rescaled components `a_i • C_i` satisfy the reduced-form Zariski
data: symmetry and the weighted row relation give the zero row sums,
positivity is preserved, and connectivity transfers through the diagonal
rescaling. Hence the existing orthogonal-projection machinery applies.
(As an `abbrev`, the index type is reducibly `W.ι`.) -/
abbrev WeightedZariskiFibreData.toZariski : ZariskiFibreData S where
  ι := W.ι
  fintype := W.fintype
  comp := fun i => W.mult i • W.comp i
  row_zero := by
    intro i
    have hsmul : ∀ j : W.ι,
        S.pair (W.mult i • W.comp i) (W.mult j • W.comp j)
          = W.mult i * (S.pair (W.comp i) (W.comp j) * W.mult j) := by
      intro j
      rw [S.smul_left, S.toCalcPairing.smul_right]
      ring
    calc ∑ j : W.ι, S.pair (W.mult i • W.comp i) (W.mult j • W.comp j)
        = ∑ j : W.ι, W.mult i * (S.pair (W.comp i) (W.comp j) * W.mult j) :=
          Finset.sum_congr rfl (fun j _ => hsmul j)
      _ = W.mult i * (∑ j : W.ι, S.pair (W.comp i) (W.comp j) * W.mult j) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [W.fibre_orth i, mul_zero]
  off_nonneg := by
    intro i j hij
    have hsmul : S.pair (W.mult i • W.comp i) (W.mult j • W.comp j)
        = W.mult i * W.mult j * S.pair (W.comp i) (W.comp j) := by
      rw [S.smul_left, S.toCalcPairing.smul_right]
      ring
    rw [hsmul]
    exact mul_nonneg
      (mul_nonneg (le_of_lt (W.mult_pos i)) (le_of_lt (W.mult_pos j)))
      (W.off_nonneg i j hij)
  connected := by
    intro i j
    have heq : (fun i j : W.ι =>
        S.pair (W.mult i • W.comp i) (W.mult j • W.comp j))
        = scaledFibreMatrix W.mat W.mult := by
      funext i j
      show S.pair (W.mult i • W.comp i) (W.mult j • W.comp j) = _
      unfold scaledFibreMatrix WeightedZariskiFibreData.mat
      rw [S.smul_left, S.toCalcPairing.smul_right]
      ring
    rw [heq]
    exact scaledFibreMatrix_reachable W.mat W.mult W.mult_pos
      (W.connected i j)

/-- The Zariski fibre of the rescaled data is the full weighted fibre. -/
theorem WeightedZariskiFibreData.toZariski_fibre_eq :
    W.toZariski.fibre = W.fibreDiv :=
  rfl

/-- The `DecidableEq` instance propagates through `toZariski`. -/
instance WeightedZariskiFibreData.toZariski_decEq :
    DecidableEq W.toZariski.ι := W.decEq

end ArithCoh.Faltings.Calculus
