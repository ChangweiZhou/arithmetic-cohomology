module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckAnalyticOverlap
public import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false

/-!
# Explicit open TWO-ORIGINAL-CURVE analytic annulus around the plumbing seam

An open intersection of the two original marked chart targets
is not enough by itself for a useful local neck atlas: we need
a UNIFORM two-sided collar around the balanced physical seam.

The pre-existing original compact exterior cap data contain
auxiliary outer chart radii b_plus,b_minus strictly bigger
than the physical cut logarithmic radius a. They were used
independently for the genuine original harmonic DtN operators.

Here that SAME ORIGINAL data constructs an explicit open
complex annulus contained in BOTH original holomorphic chart
targets under the actual plumbing transition:
  R_in(t)  = ||t||/exp(b_minus)  < ||z|| <
  R_out(t) = exp(b_plus).

The balanced physical circle ||z||=exp(a)=sqrt(||t||)
is STRICTLY inside this annulus, not merely in its closure:
  R_in(t) < exp(a) < R_out(t).

For every point of this explicit annulus,
  - the plus original inverse chart is defined at z;
  - the minus original inverse chart is defined at t/z;
  - both coordinates are nonzero;
  - the exact original reciprocal transition is holomorphic,
    with nonzero Jacobian -t/z².

Unlike an abstract collar existence axiom or a free Fourier
small parameter, all radii and inequalities are derived
from the original compact-curve chart cutoff inclusions
and the SAME true physical parameter t.

This closes the open uniform collar INPUT for the neck-chart
homeomorphism. Its topological embedding/openness and global
holomorphic family remain further obligations.

SOURCE ONLY, no compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance originalAnnulusPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance originalAnnulusMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- Inner edge of an explicit open holomorphic collar;
the ORIGINAL negative-side auxiliary chart radius controls it. -/
def OriginalBalancedCutPlumbing.neckInnerRadius : ℝ :=
  ‖pl.t‖ / Real.exp pl.minus.b

/-- Outer edge comes from the ORIGINAL positive-side
auxiliary chart radius, already part of its geometric DtN data. -/
def OriginalBalancedCutPlumbing.neckOuterRadius : ℝ :=
  Real.exp pl.plus.b

/-- The TRUE physical small annulus simultaneously contained
in the two ORIGINAL marked complex-curve chart targets under
the exact holomorphic transition z_minus=t/z_plus. -/
def OriginalBalancedCutPlumbing.uniformNeckAnnulus : Set ℂ :=
  {z | pl.neckInnerRadius < ‖z‖ ∧
        ‖z‖ < pl.neckOuterRadius}

/-- Both edges are positive, since the actual plumbing
parameter is noncentral and the original radii are positive. -/
theorem OriginalBalancedCutPlumbing.neckInnerRadius_pos :
    0 < pl.neckInnerRadius :=
  div_pos (norm_pos_iff.mpr pl.ht)
    (Real.exp_pos pl.minus.b)

/-- The original compact-negative-curve chart cutoff b_minus
proves the INNER annular radius is STRICTLY below the actual
physical balanced sewing circle. -/
theorem OriginalBalancedCutPlumbing.neckInnerRadius_lt_seam :
    pl.neckInnerRadius < Real.exp a := by
  have hr : 0 < Real.exp a := Real.exp_pos a
  have hb : Real.exp a < Real.exp pl.minus.b :=
    Real.exp_lt_exp.mpr pl.minus.hab
  have hProduct :
      Real.exp a * Real.exp a <
        Real.exp a * Real.exp pl.minus.b :=
    mul_lt_mul_of_pos_left hb hr
  unfold OriginalBalancedCutPlumbing.neckInnerRadius
  apply (div_lt_iff₀ (Real.exp_pos pl.minus.b)).mpr
  rw [pl.norm_parameter_eq_cutRadius_sq]
  calc
    (Real.exp a)^2 =
        Real.exp a * Real.exp a := pow_two _
    _ < Real.exp a * Real.exp pl.minus.b := hProduct
    _ = Real.exp pl.minus.b * Real.exp a := mul_comm _ _

/-- The original compact-positive-curve chart cutoff b_plus
proves the physical seam is STRICTLY INSIDE the outer collar. -/
theorem OriginalBalancedCutPlumbing.seam_lt_neckOuterRadius :
    Real.exp a < pl.neckOuterRadius :=
  Real.exp_lt_exp.mpr pl.plus.hab

/-- The complex annulus is open in the ACTUAL Euclidean
complex topology; there is no independently chosen
chart domain on the sewn point quotient. -/
theorem OriginalBalancedCutPlumbing.uniformNeckAnnulus_isOpen :
    IsOpen pl.uniformNeckAnnulus := by
  change IsOpen
    ((fun z : ℂ => ‖z‖) ⁻¹'
      Set.Ioo pl.neckInnerRadius pl.neckOuterRadius)
  exact isOpen_Ioo.preimage continuous_norm

/-- EVERY point of this explicit annulus lies in the
previously constructed genuinely ORIGINAL two-curve chart
target intersection and has a valid reciprocal coordinate. -/
theorem OriginalBalancedCutPlumbing.uniformNeckAnnulus_subset_neck :
    pl.uniformNeckAnnulus ⊆ pl.neckCoordinateSet := by
  intro z hz
  have hzpos : 0 < ‖z‖ :=
    (pl.neckInnerRadius_pos).trans hz.1
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hPlus : z ∈ pl.plus.originalChart.target := by
    apply pl.plus.closedDisk_subset_chart
    change ‖z‖ ≤ Real.exp pl.plus.b
    exact hz.2.le
  have hT :
      ‖pl.t‖ < Real.exp pl.minus.b * ‖z‖ :=
    (div_lt_iff₀ (Real.exp_pos pl.minus.b)).mp hz.1
  have hMinusNorm : ‖pl.t / z‖ < Real.exp pl.minus.b := by
    rw [norm_div]
    exact (div_lt_iff₀ hzpos).mpr
      (by simpa only [mul_comm] using hT)
  have hMinus : pl.t / z ∈
      pl.minus.originalChart.target := by
    apply pl.minus.closedDisk_subset_chart
    change ‖pl.t / z‖ ≤ Real.exp pl.minus.b
    exact hMinusNorm.le
  exact ⟨hz0,hPlus,hMinus⟩

/-- The ACTUAL entire balanced seam circle is strictly
interior to the explicit two-original-curve open annulus.
There is a genuine collar on BOTH physical sides. -/
theorem OriginalBalancedCutPlumbing.seamCircle_subset_uniformAnnulus :
    pl.seamComplexCircle ⊆ pl.uniformNeckAnnulus := by
  intro z hz
  exact ⟨hz ▸ pl.neckInnerRadius_lt_seam,
    hz ▸ pl.seam_lt_neckOuterRadius⟩

/-- Radius-level nondegeneracy of the genuine original
analytic collar: it straddles the balanced physical seam
in strictly the required order. -/
theorem OriginalBalancedCutPlumbing.uniformNeckAnnulus_straddles :
    0 < pl.neckInnerRadius ∧
    pl.neckInnerRadius < Real.exp a ∧
    Real.exp a < pl.neckOuterRadius :=
  ⟨pl.neckInnerRadius_pos,
    pl.neckInnerRadius_lt_seam,
    pl.seam_lt_neckOuterRadius⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
