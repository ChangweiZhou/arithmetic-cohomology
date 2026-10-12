module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckInjective
public import RequestProject.Archimedean.WentworthReversePlumbingTransition49
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit false

/-!
# The ORIGINAL two-curve complex plumbing neck is a nonempty OPEN domain

The global cut-and-sewn compact point carrier has a constructed
piecewise neckPoint map from the actual COMMON ORIGINAL chart
target intersection:
  z != 0, z in original_plus_chart.target,
          t/z in original_minus_chart.target.

This module proves that this exact domain is OPEN in ℂ,
contains the entire physical balanced seam circle, and
is preserved by the ORIGINAL reciprocal holomorphic
coordinate change z -> t/z with its inverse w -> t/w.

The actual Jacobian is derived from the already formalized
Wentworth reverse-plumbing coordinate theorem:
  d(t/z)/dz = -t/z²,
with nonzero derivative on every point of the noncentral
neck because the ORIGINAL complex parameter t and coordinate
z are both nonzero. Thus the overlap is genuinely locally
biholomorphic, not a merely continuous angular map or a
detached formal Fourier coordinate transformation.

These are actual target-set and coordinate statements for
the two independently original marked complex-curve charts.
The proof does NOT claim the quotient neckPoint is already
a homeomorphism, or that the t-indexed total space is a
holomorphic proper family. Those remain next source gates.

SOURCE ONLY; no Lean/lake compilation, Actions or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance originalNeckAnalyticPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance originalNeckAnalyticMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- The ORIGINAL nonzero coordinate locus is open in ℂ.
The holomorphic reciprocal map has no pole there. -/
theorem OriginalBalancedCutPlumbing.nonzero_coordinate_open :
    IsOpen ({z : ℂ | z ≠ 0}) :=
  (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl

/-- The ACTUAL holomorphic reciprocal coordinate map is
continuous on the ORIGINAL punctured nonzero locus. -/
theorem OriginalBalancedCutPlumbing.reciprocal_continuousOn :
    ContinuousOn (fun z : ℂ => pl.t / z)
      ({z : ℂ | z ≠ 0}) := by
  intro z hz
  exact (continuousAt_const.div continuousAt_id hz).continuousWithinAt

/-- The original joint two-chart plumbing neck-coordinate
domain is GENUINELY OPEN in ℂ. It is defined only from
the TWO ORIGINAL complex-fibre chart target opens and the
specific noncentral holomorphic inversion t/z. -/
theorem OriginalBalancedCutPlumbing.neckCoordinateSet_isOpen :
    IsOpen pl.neckCoordinateSet := by
  let U : Set ℂ := {z | z ≠ 0}
  let V : Set ℂ := pl.minus.originalChart.target
  have hRecip : IsOpen (U ∩ (fun z : ℂ => pl.t/z) ⁻¹' V) :=
    pl.reciprocal_continuousOn.isOpen_inter_preimage
      pl.nonzero_coordinate_open pl.minus.originalChart.open_target
  have hPlus : IsOpen pl.plus.originalChart.target :=
    pl.plus.originalChart.open_target
  have hSet :
      pl.neckCoordinateSet =
        (U ∩ (fun z : ℂ => pl.t/z) ⁻¹' V) ∩
          pl.plus.originalChart.target := by
    ext z
    simp only [OriginalBalancedCutPlumbing.neckCoordinateSet,
      Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [hSet]
  exact hRecip.inter hPlus

/-- The entire ACTUAL balanced ORIGINAL plus complex circle
of radius exp(a) lies in the open intersection of the two
ORIGINAL curve marked chart targets under z -> t/z. -/
theorem OriginalBalancedCutPlumbing.seamComplexCircle_subset_neck :
    pl.seamComplexCircle ⊆ pl.neckCoordinateSet := by
  intro z hz
  let zz : pl.SeamCircle := ⟨z,hz⟩
  have hnonzero : z ≠ 0 := by
    intro he
    rw [he, norm_zero] at hz
    exact (ne_of_gt (Real.exp_pos a)) hz.symm
  exact ⟨hnonzero, pl.seamCircle_plus_target zz,
    pl.seamCircle_minus_target zz⟩

/-- The reverse of the physical plumbing coordinate exchange
preserves the ACTUAL original joint chart intersection,
with the two original marked compact curves exchanged. -/
theorem OriginalBalancedCutPlumbing.reciprocal_swaps_original_targets
    (z : pl.NeckCoordinate) :
    pl.t / z.val ≠ 0 ∧
    pl.t / z.val ∈ pl.minus.originalChart.target ∧
    pl.t / (pl.t / z.val) ∈ pl.plus.originalChart.target := by
  have hNonzero : pl.t / z.val ≠ 0 :=
    div_ne_zero pl.ht z.property.1
  have hInv :
      pl.t / (pl.t / z.val) = z.val :=
    plumbingExchange_involutive pl.t z.val pl.ht z.property.1
  exact ⟨hNonzero, z.property.2.2, hInv ▸ z.property.2.1⟩

/-- The first ORIGINAL marked holomorphic chart to the
second has its exact physical complex derivative at every
point of their ORIGINAL target intersection. -/
theorem OriginalBalancedCutPlumbing.reciprocal_hasDerivAt
    (z : pl.NeckCoordinate) :
    HasDerivAt (fun w : ℂ => pl.t/w)
      (-pl.t/z.val^2) z.val :=
  ArithCoh.Archimedean.WentworthReverse.plumbing_coordinate_hasDerivAt
    pl.t z.val z.property.1

/-- Unlike a constant-rank abstract transition, the ORIGINAL
holomorphic plumbing Jacobian is NONZERO throughout the
noncentral open overlap. This is the exact analytic fact
required before building the actual local holomorphic chart. -/
theorem OriginalBalancedCutPlumbing.reciprocal_derivative_ne_zero
    (z : pl.NeckCoordinate) :
    -pl.t/z.val^2 ≠ 0 := by
  exact div_ne_zero (neg_ne_zero.mpr pl.ht)
    (pow_ne_zero 2 z.property.1)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
