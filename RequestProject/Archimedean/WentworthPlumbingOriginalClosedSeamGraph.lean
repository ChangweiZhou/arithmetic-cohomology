module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckInjective
public import RequestProject.Archimedean.ComplexFibreHausdorff
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalCompactness
public import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

/-!
# The ORIGINAL two-curve geometric sewing relation has a CLOSED graph

The first global cut quotient had injective positive/negative
inclusions and the exactly generated seam equivalence, but
Hausdorffness of the final quotient was the first unsolved
topological obstruction.

Here we supply its essential original geometric input:
the cross-cap boundary graph of the actual equation
    z_plus z_minus = t, |z_plus|=|z_minus|=sqrt(|t|)
is COMPACT (hence CLOSED) inside the PRODUCT of the two
already-proved Hausdorff ORIGINAL cut complex curve spaces.

CRITICAL: we do NOT try to prove compactness by treating
the real angle lift theta∈R as compact or continuous under
the branch-cut function arg. Instead, parametrize the TRUE
seam by the compact complex Euclidean sphere |z|=sqrt(|t|).
Both original inverse marked holomorphic charts are continuous
on this genuine circle, and t/z is continuous because z != 0.

The image is exactly the previously constructed original
cross-cap seam relation, by the original complex polar
identity. No abstract closed-boundary identification input
is supplied. This is the precise closed-graph precursor for
Hausdorffness of the quotient and the collar atlas.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance seamGraphPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance seamGraphMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- The genuine PHYSICAL complex circle used to sew the
two original compact curves, not an arbitrary abstract
Fourier-mode circle or a noncompact real angular lift. -/
def OriginalBalancedCutPlumbing.seamComplexCircle : Set ℂ :=
  {z | ‖z‖ = Real.exp a}

/-- The ACTUAL radius-exp(a) seam circle in ℂ is compact,
because it is exactly the Euclidean metric sphere. -/
theorem OriginalBalancedCutPlumbing.seamComplexCircle_compact :
    IsCompact pl.seamComplexCircle := by
  change IsCompact (Metric.sphere (0 : ℂ) (Real.exp a))
  exact isCompact_sphere _ _

/-- Original actual t-dependent compact circle, with
its induced topology rather than a chosen angular lift. -/
abbrev OriginalBalancedCutPlumbing.SeamCircle :=
  {z : ℂ // z ∈ pl.seamComplexCircle}

local instance originalSeamCircleCompact :
    CompactSpace pl.SeamCircle :=
  isCompact_iff_compactSpace.mp pl.seamComplexCircle_compact

/-- Every actual physical circle coordinate belongs to
the ORIGINAL plus chart target, by the original geometric
closed disk inclusion. -/
theorem OriginalBalancedCutPlumbing.seamCircle_plus_target
    (z : pl.SeamCircle) :
    z.val ∈ pl.plus.originalChart.target := by
  apply pl.plus.closedDisk_subset_chart
  change ‖z.val‖ ≤ Real.exp a
  exact z.property.le

/-- Its reciprocal t/z belongs to the ORIGINAL minus chart
target. This is an actual geometric balanced-radius identity. -/
theorem OriginalBalancedCutPlumbing.seamCircle_minus_target
    (z : pl.SeamCircle) :
    pl.t / z.val ∈ pl.minus.originalChart.target := by
  apply pl.minus.closedDisk_subset_chart
  change ‖pl.t / z.val‖ ≤ Real.exp a
  have hr : ‖z.val‖ = balancedRadius pl.t :=
    z.property.trans pl.hBalanced
  rw [show pl.t / z.val = plumbingExchange pl.t z.val by rfl]
  rw [plumbingExchange_balanced_norm pl.t z.val pl.ht hr,
      ← pl.hBalanced]

/-- Original curve PLUS seam point directly from the
physical compact complex sphere, eliminating the
noncontinuous real-argument branch from the construction. -/
noncomputable def OriginalBalancedCutPlumbing.seamPlusOfCircle
    (z : pl.SeamCircle) : pl.plus.CutPoint := by
  refine ⟨pl.plus.originalChart.symm z.val, ?_⟩
  intro hSource
  rw [pl.plus.originalChart.right_inv (pl.seamCircle_plus_target z)]
  exact z.property.ge

/-- Original curve MINUS seam point from the genuine
reciprocal coordinate t/z on the SAME physical complex sphere. -/
noncomputable def OriginalBalancedCutPlumbing.seamMinusOfCircle
    (z : pl.SeamCircle) : pl.minus.CutPoint := by
  refine ⟨pl.minus.originalChart.symm (pl.t / z.val), ?_⟩
  intro hSource
  rw [pl.minus.originalChart.right_inv (pl.seamCircle_minus_target z)]
  have hnorm :
      ‖pl.t / z.val‖ = Real.exp a := by
    have hr : ‖z.val‖ = balancedRadius pl.t :=
      z.property.trans pl.hBalanced
    exact (plumbingExchange_balanced_norm
      pl.t z.val pl.ht hr).trans pl.hBalanced.symm
  exact hnorm.ge

/-- The original PLUS curve point from a physical seam
complex coordinate agrees with the old actual angular point
for ANY choice of real angular lift. -/
theorem OriginalBalancedCutPlumbing.seamPlusOfCircle_angle
    (z : pl.SeamCircle) :
    pl.seamPlusOfCircle z = pl.plus.seamPoint z.val.arg := by
  apply Subtype.ext
  change pl.plus.originalChart.symm z.val =
    pl.plus.originalChart.symm
      (circlePoint (Real.exp a) z.val.arg)
  rw [pl.eq_circlePoint_of_norm_eq z.val z.property]

/-- The actual reciprocal counterpart agrees with the
old negative-cap original angular point, including
the true phase shift arg(t) and sign reversal. -/
theorem OriginalBalancedCutPlumbing.seamMinusOfCircle_angle
    (z : pl.SeamCircle) :
    pl.seamMinusOfCircle z =
      pl.minus.seamPoint (pl.t.arg-z.val.arg) := by
  apply Subtype.ext
  change pl.minus.originalChart.symm (pl.t / z.val) =
    pl.minus.originalChart.symm
      (circlePoint (Real.exp a) (pl.t.arg-z.val.arg))
  have hz := pl.eq_circlePoint_of_norm_eq z.val z.property
  rw [hz, pl.hBalanced]
  exact congrArg pl.minus.originalChart.symm
    (plumbingExchange_balanced_circlePoint pl.t pl.ht z.val.arg)

/-- The plus original inverse holomorphic chart restricted
to the physical compact circle gives an ACTUAL continuous
map to the positive cut point space. -/
theorem OriginalBalancedCutPlumbing.seamPlusOfCircle_continuous :
    Continuous pl.seamPlusOfCircle := by
  have hChart :
      Continuous (fun z : pl.SeamCircle =>
        pl.plus.originalChart.symm z.val) :=
    pl.plus.originalChart.symm.continuousOn.comp_continuous
      continuous_subtype_val (fun z => pl.seamCircle_plus_target z)
  exact continuous_subtype_mk _ hChart

/-- The minus original inverse holomorphic chart evaluated
at t/z is likewise continuous on the SAME actual sphere;
no discontinuous branch of arg occurs in this map. -/
theorem OriginalBalancedCutPlumbing.seamMinusOfCircle_continuous :
    Continuous pl.seamMinusOfCircle := by
  have hNonzero (z : pl.SeamCircle) : z.val ≠ 0 := by
    have hr : 0 < Real.exp a := Real.exp_pos a
    intro hz
    have hh := z.property
    rw [hz, norm_zero] at hh
    exact (ne_of_gt hr) hh.symm
  have hRecip :
      Continuous (fun z : pl.SeamCircle => pl.t / z.val) :=
    continuous_const.div continuous_subtype_val hNonzero
  have hChart :
      Continuous (fun z : pl.SeamCircle =>
        pl.minus.originalChart.symm (pl.t / z.val)) :=
    pl.minus.originalChart.symm.continuousOn.comp_continuous
      hRecip (fun z => pl.seamCircle_minus_target z)
  exact continuous_subtype_mk _ hChart

/-- EXACT ORIGINAL geometric cross-cap matched point
pair, with both original compact curve cut carriers retained. -/
def OriginalBalancedCutPlumbing.seamPairOnCircle
    (z : pl.SeamCircle) :
    pl.plus.CutPoint × pl.minus.CutPoint :=
  (pl.seamPlusOfCircle z, pl.seamMinusOfCircle z)

/-- The actual pair map is continuous on a COMPACT domain,
using the two original marked holomorphic chart inverses. -/
theorem OriginalBalancedCutPlumbing.seamPairOnCircle_continuous :
    Continuous pl.seamPairOnCircle :=
  pl.seamPlusOfCircle_continuous.prodMk
    pl.seamMinusOfCircle_continuous

/-- The set of genuine positive/negative original curve
boundary point pairs is the RANGE of a continuous map of
the compact original physical complex circle. -/
def OriginalBalancedCutPlumbing.crossCapSeamGraph :
    Set (pl.plus.CutPoint × pl.minus.CutPoint) :=
  Set.range pl.seamPairOnCircle

/-- The compact-circle graph is EXACTLY the original
angular seam generator relation, not merely a contained
set or an independently imposed boundary homeomorphism. -/
theorem OriginalBalancedCutPlumbing.mem_crossCapSeamGraph_iff
    (p : pl.plus.CutPoint) (q : pl.minus.CutPoint) :
    (p,q) ∈ pl.crossCapSeamGraph ↔
      ∃ theta : ℝ,
        p = pl.plus.seamPoint theta ∧
        q = pl.minus.seamPoint (pl.t.arg-theta) := by
  constructor
  · rintro ⟨z, h⟩
    have hp := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    refine ⟨z.val.arg, ?_, ?_⟩
    · exact hp.symm.trans (pl.seamPlusOfCircle_angle z)
    · exact hq.symm.trans (pl.seamMinusOfCircle_angle z)
  · rintro ⟨theta, rfl, rfl⟩
    refine ⟨⟨circlePoint (Real.exp a) theta, ?_⟩, ?_⟩
    · exact circlePoint_norm _ _ (Real.exp_pos _).le
    · apply Prod.ext
      · apply Subtype.ext
        rfl
      · apply Subtype.ext
        have hp : circlePoint (Real.exp a) theta ≠ 0 := by
          intro hz
          have hh := circlePoint_norm (Real.exp a) theta (Real.exp_pos _).le
          rw [hz, norm_zero] at hh
          exact (ne_of_gt (Real.exp_pos a)) hh.symm
        change pl.minus.originalChart.symm
          (pl.t / circlePoint (Real.exp a) theta) =
          pl.minus.originalChart.symm
            (circlePoint (Real.exp a) (pl.t.arg-theta))
        rw [pl.hBalanced]
        exact congrArg pl.minus.originalChart.symm
          (plumbingExchange_balanced_circlePoint pl.t pl.ht theta)

/-- The ACTUAL geometric cross-cap seam relation is compact:
this is NOT claimed from a real-angle parametrization, but
from the genuine compact COMPLEX circle |z|=sqrt(||t||). -/
theorem OriginalBalancedCutPlumbing.crossCapSeamGraph_compact :
    IsCompact pl.crossCapSeamGraph := by
  letI : CompactSpace pl.SeamCircle :=
    isCompact_iff_compactSpace.mp pl.seamComplexCircle_compact
  exact isCompact_range pl.seamPairOnCircle_continuous

/-- MAIN CLOSED-SEWING prerequisite: the ACTUAL cross-cap
boundary identification graph is CLOSED in the product of
the two ORIGINAL compact cut curve spaces. The original
curve Hausdorffness has been proved independently from
its arithmetic-projective geometry, and is reused. -/
theorem OriginalBalancedCutPlumbing.crossCapSeamGraph_closed :
    IsClosed pl.crossCapSeamGraph := by
  letI : T2Space (ComplexRationalPoint pl.plus.C σ) :=
    complexRationalPoint_t2Space pl.plus.C σ
  letI : T2Space (ComplexRationalPoint pl.minus.C σ) :=
    complexRationalPoint_t2Space pl.minus.C σ
  letI : T2Space pl.plus.CutPoint := inferInstance
  letI : T2Space pl.minus.CutPoint := inferInstance
  exact pl.crossCapSeamGraph_compact.isClosed

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
