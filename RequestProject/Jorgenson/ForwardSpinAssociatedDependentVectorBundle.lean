module

public import RequestProject.Jorgenson.ForwardSpinAssociatedDependentChartLinearity
public import RequestProject.Jorgenson.ForwardSpinAssociatedBundleCoordChange
public import RequestProject.Jorgenson.ForwardSpinAssociatedFlatTransitions
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Tactic.FunProp

/-!
# Jorgenson J09d2c5 — actual global COMPLEX VectorBundle on the original spin sign line

The original sign-associated geometric fibres E_y, their
homeomorphic dependent total space, global Mathlib FiberBundle
instance and fibrewise complex-linear local trivializations
have now been constructed in independent source modules.

The remaining global Mathlib VectorBundle condition is
continuity of the coordinate-change family as a map to
continuous linear operators

  z ↦ T_i.coordChangeL ℂ T_j z : ℂ →L[ℂ] ℂ

on the overlap of genuine ORIGINAL base covering charts.

The old actual physical deck/line source proves that the
corresponding coordinate change acts on v∈ℂ as

  g_ij(z)*v,   g_ij(z)∈{+1,-1},

where the sign function is CONTINUOUS (indeed locally constant)
in the real topology of the original elliptic base.

This source identifies the ACTUAL dependent Chart.coordChangeL
with multiplication by that same genuine original g_ij.
Since scalar multiplication in the Banach space of complex
continuous-linear endomorphisms is continuous, the full
operator-valued coordinate change is ContinuousOn on every
overlap. It is not installed as a free continuity premise.

Together with the separately proved linearity of the
actual first-sheet local charts, this supplies an
honest Mathlib `VectorBundle ℂ ℂ E` source candidate,
over the original B = ℂ/(ℤ+τℤ). Its transition representation
is locally constant and unitary, not an arbitrary complex gauge.

CAUTION: a topological complex VectorBundle is not by itself
a HOLOMORPHIC line bundle or a CLOSED dbar/adjoint.
Smooth/holomorphic section and unbounded operator comparisons
remain open and will be logged separately.

NO Lean/Lake compilation, tests, CI/Actions or new branch.
All declarations are uncompiled proof source candidates.
-/

@[expose] public noncomputable section

open Set Topology Bundle

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The old physical quotient and new dependent bundle local
coordinates are EXACTLY the same original geometric sign-line
trivializations, only transported by a global homeomorphism. -/
theorem originalSpinDependentBundle_coordChange_eq_sign
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (z : OriginalSpinGeometricBase a b hb)
    (hi : z ∈ originalSpinCoverFrameBase c a b hb yi)
    (hj : z ∈ originalSpinCoverFrameBase c a b hb yj)
    (v : ℂ) :
    (originalSpinDependentBundleTrivialization c a b hb yi).coordChange
        (originalSpinDependentBundleTrivialization c a b hb yj)
        z v =
      originalSpinFrameOverlapSign c a b hb yi yj
        ⟨z,⟨hi,hj⟩⟩ * v := by
  have h := originalSpinAssociatedBundle_coordChange_eq_sign
    c a b hb yi yj z hi hj v
  simpa [originalSpinDependentBundleTrivialization,
    originalSpinDependentRawLocalPartialHomeomorph,
    Trivialization.coordChange,
    originalSpinDependentTotalHomeomorph] using h

/-- On an ACTUAL original base chart overlap, the continuous
linear coordinate-change endomorphism is precisely scalar
multiplication of the IDENTITY continuous linear operator
by the independently proved deck sign g_ij(z). -/
theorem originalSpinDependentBundle_coordChangeL_eq_sign
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (z : OriginalSpinGeometricBase a b hb)
    (hi : z ∈ originalSpinCoverFrameBase c a b hb yi)
    (hj : z ∈ originalSpinCoverFrameBase c a b hb yj) :
    ((originalSpinDependentBundleTrivialization c a b hb yi).coordChangeL ℂ
        (originalSpinDependentBundleTrivialization c a b hb yj)
        z : ℂ →L[ℂ] ℂ) =
      originalSpinFrameOverlapSign c a b hb yi yj
        ⟨z,⟨hi,hj⟩⟩ • (1 : ℂ →L[ℂ] ℂ) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  rw [Trivialization.coordChangeL_apply' (R := ℂ)
    (originalSpinDependentBundleTrivialization c a b hb yi)
    (originalSpinDependentBundleTrivialization c a b hb yj)
    (show z ∈ _ ∩ _ from ⟨hi,hj⟩) v]
  rw [← originalSpinDependentBundle_coordChange_eq_sign
    c a b hb yi yj z hi hj v]
  rfl

/-- Actual original sign-line coordinate changes are
CONTINUOUS AS ENDOMORPHISM-VALUED MAPS on their genuine
open overlap, not merely pointwise continuous on ℂ.
The proof uses the previously constructed actual
continuous ±1 sign function and continuous scalar action
on `ℂ →L[ℂ] ℂ`. -/
theorem originalSpinDependentBundle_coordChangeL_continuousOn
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb) :
    ContinuousOn
      (fun z : OriginalSpinGeometricBase a b hb =>
        ((originalSpinDependentBundleTrivialization c a b hb yi).coordChangeL ℂ
            (originalSpinDependentBundleTrivialization c a b hb yj)
            z : ℂ →L[ℂ] ℂ))
      (originalSpinCoverFrameBase c a b hb yi ∩
        originalSpinCoverFrameBase c a b hb yj) := by
  rw [continuousOn_iff_continuous_restrict]
  let W := originalSpinFrameOverlap c a b hb yi yj
  have hcont :
      Continuous (fun z : W =>
        (originalSpinFrameOverlapSign c a b hb yi yj z) •
          (1 : ℂ →L[ℂ] ℂ)) :=
    (originalSpinFrameOverlapSign c a b hb yi yj).continuous.smul
      continuous_const
  have hEq :
      (fun z : W =>
        ((originalSpinDependentBundleTrivialization c a b hb yi).coordChangeL ℂ
            (originalSpinDependentBundleTrivialization c a b hb yj)
            z.val : ℂ →L[ℂ] ℂ)) =
        (fun z : W =>
          (originalSpinFrameOverlapSign c a b hb yi yj z) •
            (1 : ℂ →L[ℂ] ℂ)) := by
    funext z
    exact originalSpinDependentBundle_coordChangeL_eq_sign
      c a b hb yi yj z.val z.property.1 z.property.2
  change Continuous (fun z : W =>
        ((originalSpinDependentBundleTrivialization c a b hb yi).coordChangeL ℂ
            (originalSpinDependentBundleTrivialization c a b hb yj)
            z.val : ℂ →L[ℂ] ℂ))
  rw [hEq]
  exact hcont

/-- MAIN original J09d2c5 Mathlib VectorBundle source endpoint.
All data concern the ACTUAL double-cover sign-associated
geometric complex line; no independent arbitrary bundle is
introduced. The global fibre bundles, complex line operations,
linear frames and operator-continuous ±1 transitions are
produced upstream, without any target eta/Quillen fields. -/
noncomputable instance originalSpinDependentVectorBundle
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    VectorBundle ℂ ℂ (OriginalSpinAssociatedFiber c a b hb) where
  trivialization_linear' := by
    intro e hAtlas
    obtain ⟨y,rfl⟩ := hAtlas.out
    infer_instance
  continuousOn_coordChange' := by
    intro e e' hAtlas hAtlas'
    obtain ⟨yi,rfl⟩ := hAtlas.out
    obtain ⟨yj,rfl⟩ := hAtlas'.out
    exact originalSpinDependentBundle_coordChangeL_continuousOn
      c a b hb yi yj

end ArithCoh.Jorgenson.ForwardFlatTorus
