import RequestProject.Faltings.Calculus.WeightedFibreHodgeRealization
import RequestProject.Faltings.OrthogonalDecomposition
import RequestProject.Faltings.RRToHodgeIndex
import Mathlib.Tactic

/-!
# Faltings 1984, Theorems 4(a,b,e): the fibre family and the geometric
orthogonal decomposition

`ZariskiFibreFamily` packages the actual weighted Zariski data over
finitely many places, with distinct fibres mutually orthogonal
(`cross_orth`: components of distinct fibres do not intersect — geometric)
and each full fibre nonzero (`fibre_ne_zero` — geometric).

Main results:
- `verticalPart`: the total vertical projection, summing the per-fibre
  projections from `FibreProjection` (which apply to the rescaled data via
  `WeightedZariskiFibreData.toZariski`);
- `proj_orth_comp` / `proj_orth_strong`: when `D` is orthogonal to a fibre,
  the remainder is perpendicular to each of its components (the true
  orthogonal projection);
- `orth`: the decomposition property `(D - V, V) = 0` holds unconditionally;
- `vertical_nonpos`: the vertical part has nonpositive self-intersection
  (Theorem 4(a,b) attached to the whole family);
- `toOrthogonalDecompositionData`: the geometric producer eliminating the
  `hSplit`/`hOrthogonal` gap in
  `hodge_index_nonpos_of_vertical_orthogonal_decomposition`;
- `hodge_index_of_family`: the full degree-zero Hodge index from the actual
  family data plus the (analytic) RR/theta inputs.

Remaining named geometric inputs: per-fibre `fibre_orth`/`off_nonneg`/
`connected` (in `WeightedZariskiFibreData`), `cross_orth`, `fibre_ne_zero`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {X : Formal.ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {S : Formal.ArakelovSetup X Div}

/-- The actual fibre family over finitely many places. -/
structure ZariskiFibreFamily (S : Formal.ArakelovSetup X Div) where
  Place : Type*
  fintypePlace : Fintype Place
  decEqPlace : DecidableEq Place
  fibre : Place → WeightedZariskiFibreData S
  fibre_ne_zero : ∀ v, (fibre v).fibreDiv ≠ 0
  cross_orth : ∀ v w : Place, v ≠ w → ∀ i j,
    S.pair ((fibre v).comp i) ((fibre w).comp j) = 0

attribute [instance] ZariskiFibreFamily.fintypePlace ZariskiFibreFamily.decEqPlace

variable (F : ZariskiFibreFamily S)

/-- The pairing distributes over place-indexed sums (left). -/
theorem ZariskiFibreFamily.pair_sum_left (s : Finset F.Place)
    (f : F.Place → Div) (E : Div) :
    S.pair (∑ v ∈ s, f v) E = ∑ v ∈ s, S.pair (f v) E := by
  induction s using Finset.induction with
  | empty => simp [S.toCalcPairing.pair_zero_left]
  | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, S.add_left, ih]

/-- The pairing distributes over place-indexed sums (right). -/
theorem ZariskiFibreFamily.pair_sum_right (D : Div) (s : Finset F.Place)
    (f : F.Place → Div) :
    S.pair D (∑ v ∈ s, f v) = ∑ v ∈ s, S.pair D (f v) := by
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      rw [S.symm]
      exact S.toCalcPairing.pair_zero_left D
  | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has,
        S.toCalcPairing.add_right, ih]

/-- The pairing distributes over subtraction (left). -/
theorem ZariskiFibreFamily.pair_sub_left (D₁ D₂ E : Div) :
    S.pair (D₁ - D₂) E = S.pair D₁ E - S.pair D₂ E := by
  have hneg : S.pair (-D₂) E = -S.pair D₂ E := by
    have h := S.add_left D₂ (-D₂) E
    rw [add_neg_cancel] at h
    have z := S.toCalcPairing.pair_zero_left E
    linarith
  calc S.pair (D₁ - D₂) E = S.pair (D₁ + -D₂) E := by rw [sub_eq_add_neg]
    _ = S.pair D₁ E + S.pair (-D₂) E := S.add_left _ _ _
    _ = S.pair D₁ E - S.pair D₂ E := by rw [hneg, sub_eq_add_neg]

/-- The per-fibre vertical projection. -/
def ZariskiFibreFamily.fibreVertical (v : F.Place) (D : Div) : Div :=
  (F.fibre v).toZariski.verticalPart D

/-- The total vertical part. -/
def ZariskiFibreFamily.verticalPart (D : Div) : Div :=
  ∑ v : F.Place, F.fibreVertical v D

/-- Unfolding the per-fibre projection when `D` is orthogonal to the fibre. -/
theorem ZariskiFibreFamily.fibreVertical_eq_of_orth (v : F.Place)
    (D : Div) (hD : S.pair D (F.fibre v).toZariski.fibre = 0) :
    F.fibreVertical v D = ∑ i : (F.fibre v).ι,
      (F.fibre v).toZariski.projCoeff D hD i • (F.fibre v).toZariski.comp i := by
  have h : F.fibreVertical v D
      = ∑ i : (F.fibre v).toZariski.ι,
        (F.fibre v).toZariski.projCoeff D hD i • (F.fibre v).toZariski.comp i := by
    unfold ZariskiFibreFamily.fibreVertical ZariskiFibreData.verticalPart
    rw [dif_pos hD]
  exact h

/-- The per-fibre projection vanishes when `D` is not orthogonal to the fibre. -/
theorem ZariskiFibreFamily.fibreVertical_eq_zero_of_not_orth
    (v : F.Place) (D : Div)
    (hD : ¬ S.pair D (F.fibre v).toZariski.fibre = 0) :
    F.fibreVertical v D = 0 := by
  unfold ZariskiFibreFamily.fibreVertical ZariskiFibreData.verticalPart
  rw [dif_neg hD]

/-- Rescaled components of distinct fibres are orthogonal. -/
theorem ZariskiFibreFamily.zariski_cross_orth (v w : F.Place)
    (hvw : v ≠ w) (i : (F.fibre v).ι) (j : (F.fibre w).ι) :
    S.pair ((F.fibre v).toZariski.comp i) ((F.fibre w).toZariski.comp j) = 0 := by
  show S.pair ((F.fibre v).mult i • (F.fibre v).comp i)
    ((F.fibre w).mult j • (F.fibre w).comp j) = 0
  rw [S.smul_left, S.toCalcPairing.smul_right,
    F.cross_orth v w hvw i j, mul_zero, mul_zero]

/-- A per-fibre vertical part is orthogonal to every other fibre's
(rescaled) components. -/
theorem ZariskiFibreFamily.fibreVertical_orth_comp (v w : F.Place)
    (hvw : v ≠ w) (D : Div) (j : (F.fibre w).ι) :
    S.pair (F.fibreVertical v D) ((F.fibre w).toZariski.comp j) = 0 := by
  by_cases hD : S.pair D (F.fibre v).toZariski.fibre = 0
  · rw [F.fibreVertical_eq_of_orth v D hD,
      (F.fibre v).toZariski.pair_sum_left]
    apply Finset.sum_eq_zero
    intro i _
    rw [S.smul_left, F.zariski_cross_orth v w hvw i j, mul_zero]
  · rw [F.fibreVertical_eq_zero_of_not_orth v D hD]
    exact S.toCalcPairing.pair_zero_left _

/-- Per-fibre vertical parts of distinct fibres are pairwise orthogonal. -/
theorem ZariskiFibreFamily.fibreVertical_pair_orth (v w : F.Place)
    (hvw : v ≠ w) (D E : Div) :
    S.pair (F.fibreVertical v D) (F.fibreVertical w E) = 0 := by
  by_cases hE : S.pair E (F.fibre w).toZariski.fibre = 0
  · rw [F.fibreVertical_eq_of_orth w E hE,
      (F.fibre w).toZariski.pair_sum_right]
    apply Finset.sum_eq_zero
    intro j _
    rw [S.toCalcPairing.smul_right,
      F.fibreVertical_orth_comp v w hvw D j, mul_zero]
  · rw [F.fibreVertical_eq_zero_of_not_orth w E hE,
      S.toCalcPairing.pair_zero_right]

/-- When `D` is orthogonal to the fibre at `w`, the total remainder is
perpendicular to each (rescaled) component of that fibre: the true
orthogonal projection property. -/
theorem ZariskiFibreFamily.proj_orth_comp (D : Div) (w : F.Place)
    (hDw : S.pair D (F.fibre w).toZariski.fibre = 0)
    (j : (F.fibre w).ι) :
    S.pair (D - F.verticalPart D) ((F.fibre w).toZariski.comp j) = 0 := by
  have hVsplit : F.verticalPart D = F.fibreVertical w D +
      ∑ v ∈ Finset.univ.erase w, F.fibreVertical v D := by
    unfold ZariskiFibreFamily.verticalPart
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
  have hcross : S.pair (∑ v ∈ Finset.univ.erase w, F.fibreVertical v D)
      ((F.fibre w).toZariski.comp j) = 0 := by
    rw [F.pair_sum_left]
    apply Finset.sum_eq_zero
    intro v hv
    exact F.fibreVertical_orth_comp v w (Finset.ne_of_mem_erase hv) D j
  have hself : S.pair (D - F.fibreVertical w D)
      ((F.fibre w).toZariski.comp j) = 0 := by
    have h := (F.fibre w).toZariski.proj_orth_strong D hDw j
    rw [F.fibreVertical_eq_of_orth w D hDw] at *
    -- h : S.pair (D - ∑ i, ...) (comp j) = 0; goal matches
    exact h
  calc S.pair (D - F.verticalPart D) ((F.fibre w).toZariski.comp j)
      = S.pair ((D - F.fibreVertical w D)
          - ∑ v ∈ Finset.univ.erase w, F.fibreVertical v D)
          ((F.fibre w).toZariski.comp j) := by rw [hVsplit]; abel
    _ = S.pair (D - F.fibreVertical w D) ((F.fibre w).toZariski.comp j)
          - S.pair (∑ v ∈ Finset.univ.erase w, F.fibreVertical v D)
            ((F.fibre w).toZariski.comp j) :=
      ZariskiFibreFamily.pair_sub_left _ _ _
    _ = 0 := by rw [hself, hcross, sub_zero]

/-- Global strong orthogonality: if `D` is orthogonal to every fibre, the
remainder is perpendicular to every component. -/
theorem ZariskiFibreFamily.proj_orth_strong (D : Div)
    (hD : ∀ v, S.pair D (F.fibre v).toZariski.fibre = 0)
    (w : F.Place) (j : (F.fibre w).ι) :
    S.pair (D - F.verticalPart D) ((F.fibre w).toZariski.comp j) = 0 :=
  F.proj_orth_comp D w (hD w) j

/-- The decomposition property `(D - V, V) = 0`, unconditionally. -/
theorem ZariskiFibreFamily.orth (D : Div) :
    S.pair (D - F.verticalPart D) (F.verticalPart D) = 0 := by
  have hexpand : S.pair (D - F.verticalPart D) (F.verticalPart D)
      = ∑ w : F.Place, S.pair (D - F.verticalPart D) (F.fibreVertical w D) := by
    unfold ZariskiFibreFamily.verticalPart
    rw [F.pair_sum_right]
  rw [hexpand]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hDw : S.pair D (F.fibre w).toZariski.fibre = 0
  · rw [F.fibreVertical_eq_of_orth w D hDw,
      (F.fibre w).toZariski.pair_sum_right]
    apply Finset.sum_eq_zero
    intro j _
    rw [S.toCalcPairing.smul_right,
      F.proj_orth_comp D w hDw j, mul_zero]
  · rw [F.fibreVertical_eq_zero_of_not_orth w D hDw]
    exact S.toCalcPairing.pair_zero_right _

/-- Each per-fibre vertical part has nonpositive self-intersection. -/
theorem ZariskiFibreFamily.fibreVertical_nonpos (v : F.Place)
    (D : Div) :
    S.pair (F.fibreVertical v D) (F.fibreVertical v D) ≤ 0 := by
  by_cases hD : S.pair D (F.fibre v).toZariski.fibre = 0
  · rw [F.fibreVertical_eq_of_orth v D hD]
    have hrewrite : (∑ i : (F.fibre v).ι,
          (F.fibre v).toZariski.projCoeff D hD i • (F.fibre v).toZariski.comp i)
        = ∑ i : (F.fibre v).ι,
          ((F.fibre v).toZariski.projCoeff D hD i * (F.fibre v).mult i)
            • (F.fibre v).comp i := by
      apply Finset.sum_congr rfl
      intro i _
      show (F.fibre v).toZariski.projCoeff D hD i
        • ((F.fibre v).mult i • (F.fibre v).comp i) = _
      rw [smul_smul]
    rw [hrewrite]
    exact (F.fibre v).actual_vertical_nonpos _
  · rw [F.fibreVertical_eq_zero_of_not_orth v D hD,
      S.toCalcPairing.pair_zero_left]

/-- The total vertical part has nonpositive self-intersection:
Theorem 4(a,b) for the whole family. -/
theorem ZariskiFibreFamily.vertical_nonpos (D : Div) :
    S.pair (F.verticalPart D) (F.verticalPart D) ≤ 0 := by
  have hexpand : S.pair (F.verticalPart D) (F.verticalPart D)
      = ∑ v : F.Place, S.pair (F.fibreVertical v D) (F.fibreVertical v D) := by
    have h1 : S.pair (F.verticalPart D) (F.verticalPart D)
        = ∑ v : F.Place, S.pair (F.fibreVertical v D) (F.verticalPart D) := by
      unfold ZariskiFibreFamily.verticalPart
      rw [F.pair_sum_left]
    rw [h1]
    apply Finset.sum_congr rfl
    intro v _
    have h2 : S.pair (F.fibreVertical v D) (F.verticalPart D)
        = ∑ w : F.Place, S.pair (F.fibreVertical v D) (F.fibreVertical w D) := by
      unfold ZariskiFibreFamily.verticalPart
      rw [F.pair_sum_right]
    rw [h2]
    have hdiag : ∑ w : F.Place, S.pair (F.fibreVertical v D) (F.fibreVertical w D)
        = S.pair (F.fibreVertical v D) (F.fibreVertical v D) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hcross : ∑ w ∈ Finset.univ.erase v,
          S.pair (F.fibreVertical v D) (F.fibreVertical w D) = 0 := by
        apply Finset.sum_eq_zero
        intro w hw
        exact F.fibreVertical_pair_orth v w
          (Ne.symm (Finset.ne_of_mem_erase hw)) D D
      rw [hcross, add_zero]
    exact hdiag
  rw [hexpand]
  apply Finset.sum_nonpos
  intro v _
  exact F.fibreVertical_nonpos v D

/-- The `AdditiveIntersection` from the Arakelov setup. -/
def ZariskiFibreFamily.toAdditiveIntersection (F : ZariskiFibreFamily S) :
    ArithCoh.Faltings.AdditiveIntersection Div :=
  { pair := S.pair,
    add_right := fun a b c => S.toCalcPairing.add_right a b c,
    symm := fun a b => S.symm a b }

/-- The geometric producer: the family supplies the top-level orthogonal
decomposition data, eliminating the `hSplit`/`hOrthogonal` gap. -/
def ZariskiFibreFamily.toOrthogonalDecompositionData :
    ArithCoh.Faltings.OrthogonalDecompositionData F.toAdditiveIntersection :=
  { verticalPart := F.verticalPart,
    orth := fun total => F.orth total }

/-- The full degree-zero Hodge index from the actual family data plus the
analytic RR/theta inputs: `I.pair total total ≤ 0`. -/
theorem ZariskiFibreFamily.hodge_index_of_family
    (omega E total : Div) (chi : Div → ℝ) (chiO degreeK : ℝ)
    (thetaHeight : ℕ → ℝ) (hNeron metricConstant growthConstant : ℝ)
    (hDegreeK : 0 < degreeK)
    (hRR : ∀ x : Div, chi x =
      ArithCoh.Faltings.rrQuadratic F.toAdditiveIntersection omega chiO x)
    (hThetaDegree : ∀ n : ℕ,
      chi (E + n • (total - F.verticalPart total)) =
        metricConstant - degreeK * thetaHeight n)
    (hThetaGrowth : ∀ n : ℕ,
      |thetaHeight n - (n : ℝ)^2 * hNeron| ≤
        growthConstant * ((n : ℝ) + 1))
    (hHeightNonneg : 0 ≤ hNeron) :
    F.toAdditiveIntersection.pair total total ≤ 0 := by
  apply ArithCoh.Faltings.hodge_index_nonpos_of_vertical_orthogonal_decomposition
    F.toAdditiveIntersection omega E total
    (total - F.verticalPart total) (F.verticalPart total)
    chi chiO degreeK thetaHeight hNeron metricConstant growthConstant
  · abel
  · exact F.orth total
  · exact F.vertical_nonpos total
  · exact hDegreeK
  · exact hRR
  · exact hThetaDegree
  · exact hThetaGrowth
  · exact hHeightNonneg

end ArithCoh.Faltings.Calculus
