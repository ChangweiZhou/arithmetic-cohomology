module

public import RequestProject.Archimedean.WentworthPlumbingOriginalPlusNeckInverseAnalytic
public import RequestProject.Archimedean.WentworthPlumbingBalancedRadiusNormal
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Analytic.Constructions

set_option autoImplicit false

/-!
# ACTUAL original complex plumbing reciprocal as a holomorphic partial homeomorphism

The separating Riemann-surface analytic gluing uses the genuine
NONCENTRAL complex plumbing equation
  z_plus * z_minus = t,   t != 0,
so the coordinate change is the complex involution
  w ↦ t/w.

The preceding Wentworth source proved this map's algebraic
involutivity and exact derivative -t/w². This file
installs it as a genuine Mathlib `OpenPartialHomeomorph ℂ ℂ`
with SOURCE AND TARGET exactly the original punctured plane:
  {w : ℂ | w != 0}.

Both inverse maps are the SAME complex reciprocal t/w.
Each is continuous on the ACTUAL punctured plane and
analytic there by the elementary complex analytic quotient
theorem; no orientation-reversed real-angle map or Fourier
basis substitution is treated as a holomorphic chart.

The nonzero original parameter t enters explicitly, not
as an arbitrary invertible boundary operator or unknown
smoothing parameter.

This actual complex partial equivalence is the final
needed concrete analytic coordinate input for proving the
negative original-chosen-core <-> sewn-neck transition
in BOTH directions on the complete corresponding domains.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- Actual original punctured complex coordinate plane,
not an abstract collar or a choice of logarithm branch. -/
def originalReciprocalPuncturedPlane : Set ℂ :=
  {z : ℂ | z ≠ 0}

/-- The genuine original complex plumbing coordinate exchange
is a nontrivial OPEN PARTIAL HOMEOMORPHISM of the punctured
plane for every nonzero original parameter t. Its inverse
is the same exact holomorphic reciprocal, and its domain
never includes the node coordinate z=0. -/
noncomputable def originalPlumbingReciprocalOpenChart
    (t : ℂ) (ht : t ≠ 0) : OpenPartialHomeomorph ℂ ℂ where
  toFun := fun z => t/z
  invFun := fun z => t/z
  source := originalReciprocalPuncturedPlane
  target := originalReciprocalPuncturedPlane
  map_source' := by
    intro z hz
    exact div_ne_zero ht hz
  map_target' := by
    intro z hz
    exact div_ne_zero ht hz
  left_inv' := by
    intro z hz
    exact plumbingExchange_involutive t z ht hz
  right_inv' := by
    intro z hz
    exact plumbingExchange_involutive t z ht hz
  open_source := by
    change IsOpen ({z : ℂ | z ≠ 0})
    exact (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
  open_target := by
    change IsOpen ({z : ℂ | z ≠ 0})
    exact (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
  continuousOn_toFun := by
    intro z hz
    exact (continuousAt_const.div continuousAt_id hz).continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    exact (continuousAt_const.div continuousAt_id hz).continuousWithinAt

/-- The ORIGINAL complex reciprocal's source is exactly
the punctured coordinate plane (no extra collar restrictions
are slipped into the analyticity statement). -/
theorem originalPlumbingReciprocalOpenChart_source
    (t : ℂ) (ht : t ≠ 0) :
    (originalPlumbingReciprocalOpenChart t ht).source =
      {z : ℂ | z ≠ 0} := rfl

/-- The ORIGINAL complex reciprocal's target is also the
same punctured plane since t/w has the same inverse. -/
theorem originalPlumbingReciprocalOpenChart_target
    (t : ℂ) (ht : t ≠ 0) :
    (originalPlumbingReciprocalOpenChart t ht).target =
      {z : ℂ | z ≠ 0} := rfl

/-- The original partial chart evaluation is exactly
the true complex plumbing coordinate t/z. -/
theorem originalPlumbingReciprocalOpenChart_apply
    (t : ℂ) (ht : t ≠ 0) (z : ℂ) :
    originalPlumbingReciprocalOpenChart t ht z = t/z := rfl

/-- The source-level complex analytic regularity of the
genuine original reciprocal OPEN partial homeomorphism. -/
theorem originalPlumbingReciprocalOpenChart_analytic
    (t : ℂ) (ht : t ≠ 0) :
    AnalyticOnNhd ℂ (originalPlumbingReciprocalOpenChart t ht)
      (originalPlumbingReciprocalOpenChart t ht).source := by
  intro z hz
  exact plumbingReciprocal_analyticAt t z hz

/-- The inverse ORIGINAL plumbing complex coordinate has
the SAME genuine analytic source and scalar formula.
This is not a formal reversibility assumption. -/
theorem originalPlumbingReciprocalOpenChart_symm_analytic
    (t : ℂ) (ht : t ≠ 0) :
    AnalyticOnNhd ℂ (originalPlumbingReciprocalOpenChart t ht).symm
      (originalPlumbingReciprocalOpenChart t ht).target := by
  intro z hz
  exact plumbingReciprocal_analyticAt t z hz

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
