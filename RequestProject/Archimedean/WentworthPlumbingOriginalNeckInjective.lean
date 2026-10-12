module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckChartDomain
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalNoncollapse

set_option autoImplicit false

/-!
# Exact injectivity of the ORIGINAL complex-fibre plumbing neck parametrization

The original sewn point carrier X_t^cut is the quotient of two genuine
compact complex-curve cuts by the actual relation z_plus*z_minus=t.
Its equivalence relation has already been proved to identify ONLY
genuine reciprocal seam points.

Here we prove the next nontrivial analytic-chart prerequisite:
the previously CONSTRUCTED piecewise neckPoint : NeckCoordinate -> X_t^cut
is INJECTIVE on its exact original two-chart overlap domain.

Within the outer half, equality of images reduces to equality of the
two original PLUS curve points, then to equality of their actual
original holomorphic chart coordinates.

Within the inner half, equality reduces to the actual MINUS original
chart coordinates t/z and t/w, and hence z=w by the nonzero original t.

Across the two halves, equality would force the strictly inner point
onto the original seam, because the only permitted cross-component
identifications are original balanced seam pairs. Yet
  norm(t/w) = norm(t)/norm(w) > sqrt(norm(t))
when norm(w) < sqrt(norm(t)). This is a contradiction.

NO abstract injective neck-chart premise and NO formal Fourier-model
replacement. In particular the theorem does not depend on a choice of
real angular lift or an assumed global holomorphic atlas.

The remaining gates are continuity, openness and a holomorphic chart,
then Hausdorffness of the actual topological quotient.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance neckInjectivityPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance neckInjectivityMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- On the ORIGINAL outer neck, the actual original positive
chart prevents any two distinct complex neck coordinates from
being identified in the sewn quotient. -/
theorem OriginalBalancedCutPlumbing.plusCutOfOuter_injective
    (z w : pl.NeckCoordinate)
    (hz : Real.exp a ≤ ‖z.val‖)
    (hw : Real.exp a ≤ ‖w.val‖)
    (heq : pl.plusCutOfOuter z hz =
      pl.plusCutOfOuter w hw) :
    z = w := by
  have hChart := congrArg
    (fun p : pl.plus.CutPoint => pl.plus.originalChart p.val) heq
  rw [pl.plusCutOfOuter_chart, pl.plusCutOfOuter_chart] at hChart
  exact Subtype.ext hChart

/-- The ORIGINAL minus chart identifies the reciprocal
coordinate t/z and, since t≠0, it determines z uniquely.
This proof uses the actual plumbing parameter, not an
abstract injectivity hypothesis for its inverse. -/
theorem OriginalBalancedCutPlumbing.minusCutOfInner_injective
    (z w : pl.NeckCoordinate)
    (hz : ‖z.val‖ ≤ Real.exp a)
    (hw : ‖w.val‖ ≤ Real.exp a)
    (heq : pl.minusCutOfInner z hz =
      pl.minusCutOfInner w hw) :
    z = w := by
  have hChart := congrArg
    (fun p : pl.minus.CutPoint => pl.minus.originalChart p.val) heq
  rw [pl.minusCutOfInner_chart, pl.minusCutOfInner_chart] at hChart
  have hProduct :
      pl.t * w.val = pl.t * z.val :=
    (div_eq_div_iff z.property.1 w.property.1).mp hChart
  have hzEq : z.val = w.val :=
    ((mul_left_cancel₀ pl.ht hProduct).symm)
  exact Subtype.ext hzEq

/-- Actual geometric CROSS-SIDE exclusion: a strictly
inner plus-coordinate point cannot represent a minus-cap
boundary point paired to an OUTER plus point.
The only possible cross identifications are balanced seam
points with norm(t/w)=sqrt(norm t), incompatible with
norm(w)<sqrt(norm t). -/
theorem OriginalBalancedCutPlumbing.outer_ne_inner
    (z w : pl.NeckCoordinate)
    (hz : Real.exp a ≤ ‖z.val‖)
    (hw : ‖w.val‖ < Real.exp a) :
    pl.inclPlus (pl.plusCutOfOuter z hz) ≠
      pl.inclMinus (pl.minusCutOfInner w hw.le) := by
  intro hEqual
  obtain ⟨theta, hP, hM⟩ :=
    (pl.inclPlus_eq_inclMinus_iff
      (pl.plusCutOfOuter z hz) (pl.minusCutOfInner w hw.le)).mp hEqual
  have hMChart := congrArg
    (fun p : pl.minus.CutPoint => pl.minus.originalChart p.val) hM
  rw [pl.minusCutOfInner_chart, pl.minus.seamPoint_chart] at hMChart
  have hMNorm :
      ‖pl.t / w.val‖ = Real.exp a := by
    rw [hMChart]
    exact circlePoint_norm _ _ (Real.exp_pos _).le
  have hwPos : 0 < ‖w.val‖ :=
    norm_pos_iff.mpr w.property.1
  have hrPos : 0 < Real.exp a := Real.exp_pos a
  rw [norm_div] at hMNorm
  have hT :
      ‖pl.t‖ = Real.exp a * ‖w.val‖ := by
    exact (div_eq_iff (ne_of_gt hwPos)).mp hMNorm |>.symm
  have hSq :
      ‖pl.t‖ = (Real.exp a)^2 :=
    pl.norm_parameter_eq_cutRadius_sq
  have hStrict :
      Real.exp a * ‖w.val‖ < (Real.exp a)^2 := by
    calc
      Real.exp a * ‖w.val‖ <
          Real.exp a * Real.exp a :=
        mul_lt_mul_of_pos_left hw hrPos
      _ = (Real.exp a)^2 := (pow_two _).symm
  rw [hSq] at hT
  exact (lt_irrefl ((Real.exp a)^2))
    (hT.symm ▸ hStrict)

/-- MAIN analytic neck prerequisite: the ACTUAL piecewise
inverse-original-chart map into the global sewn quotient
is INJECTIVE on its entire noncentral joint chart domain.

The proof uses all four genuine geometric cases and the
previous ORIGINAL quotient no-collapse theorem. It does
NOT silently assume this is a holomorphic embedding:
continuity, local openness and the manifold atlas remain
separate obligations. -/
theorem OriginalBalancedCutPlumbing.neckPoint_injective :
    Function.Injective pl.neckPoint := by
  intro z w hEq
  by_cases hz : Real.exp a ≤ ‖z.val‖
  · by_cases hw : Real.exp a ≤ ‖w.val‖
    · rw [pl.neckPoint_outer z hz,
          pl.neckPoint_outer w hw] at hEq
      exact pl.plusCutOfOuter_injective z w hz hw
        (pl.inclPlus_injective hEq)
    · have hwLt : ‖w.val‖ < Real.exp a :=
        lt_of_not_ge hw
      rw [pl.neckPoint_outer z hz,
          pl.neckPoint_inner w hwLt] at hEq
      exact False.elim (pl.outer_ne_inner z w hz hwLt hEq)
  · have hzLt : ‖z.val‖ < Real.exp a :=
      lt_of_not_ge hz
    by_cases hw : Real.exp a ≤ ‖w.val‖
    · rw [pl.neckPoint_inner z hzLt,
          pl.neckPoint_outer w hw] at hEq
      exact False.elim (pl.outer_ne_inner w z hw hzLt hEq.symm)
    · have hwLt : ‖w.val‖ < Real.exp a :=
        lt_of_not_ge hw
      rw [pl.neckPoint_inner z hzLt,
          pl.neckPoint_inner w hwLt] at hEq
      exact pl.minusCutOfInner_injective z w hzLt.le hwLt.le
        (pl.inclMinus_injective hEq)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
