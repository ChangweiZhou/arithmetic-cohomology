module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawSewingContinuous
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawFixedCoreOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNodeTopology
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-!
# COMPACT TRUE ORIGINAL SEAM COORDINATES OVER THE WHOLE t DISK

The first remaining global original-family topological gap is
HAUSDORFFNESS of the CORRECTED physical sewn total space.
It is not implied by source-candidate compact preimages of its
parameter projection, nor by the Hausdorffness of fixed fibres.

For the actual full original moving-cut RAW carrier, the only
possible nontrivial raw-point identifications are the two
orientations of the actual physical balanced seam at t≠0,
and the two original marked centers at t=0. The earlier
original fixed-t closed-equivalence source already proves
this classification on each nonzero fibre.

Parametrize the ENTIRE physical seam, including its limit
at the node, WITHOUT using the discontinuous argument t.arg:

  t ∈ FULL original complex parameter disk,
  z,w ∈ ℂ,
  ||z|| = sqrt(||t||),
  ||w|| = sqrt(||t||),
  z*w = t.

For t≠0 this is LITERALLY the balanced original physical
seam equation with two original marked-chart coordinates.
At t=0, the norm constraints force z=w=0, so the ONLY
limit of a shrinking reciprocal seam is the SAME pair of
original marked centers, not a doubled-origin ambiguity.

The seam equation and the two norm equalities are CLOSED
conditions in the continuous complex 3-variable ambient.
Moreover the original parameter bound forces BOTH coordinate
norms strictly below the unchanged initial old marked radius
R0=exp(a0). Therefore over ANY compact K in the FULL complex
base, the true seam coordinate space is CLOSED inside
  K × closedBall(0,R0) × closedBall(0,R0),
which is COMPACT.

This is the first source-level real physical input to a CLOSED
global sewing equivalence graph: the seam pair locus has a
uniform compact parametrization over K, including t=0.
No independently selected annulus, angular branch, or freely
postulated closed equivalence relation is used.

The next module maps these coordinates into the ACTUAL
original full RAW two-curve point carrier using the two
UNCHANGED original marked inverse holomorphic charts,
and proves its image is the physical seam-pair graph.
Global Hausdorffness will still require comparing the
resulting equivalence with the actual sewn quotient topology.

SOURCE ONLY. No Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- The physical original balanced seam equations on the WHOLE
unpunctured original base, including both old marked centers
when t=0. The points z,w are ACTUAL original marked coordinates. -/
def OriginalFixedTwoCurvePlumbing.fullPhysicalSeamCoordinates :
    Set (P.FullParameter × (ℂ × ℂ)) :=
  {u | ‖u.2.1‖ = balancedRadius u.1.val ∧
       ‖u.2.2‖ = balancedRadius u.1.val ∧
       u.2.1 * u.2.2 = u.1.val}

/-- The physical seam equations are simultaneously CLOSED in
the original jointly varying complex base/coordinate product. -/
theorem OriginalFixedTwoCurvePlumbing.fullPhysicalSeamCoordinates_isClosed :
    IsClosed P.fullPhysicalSeamCoordinates := by
  have hT : Continuous
      (fun u : P.FullParameter × (ℂ × ℂ) => u.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hZ : Continuous
      (fun u : P.FullParameter × (ℂ × ℂ) => u.2.1) :=
    continuous_fst.comp (continuous_snd)
  have hW : Continuous
      (fun u : P.FullParameter × (ℂ × ℂ) => u.2.2) :=
    continuous_snd.comp (continuous_snd)
  have hRadius : Continuous
      (fun u : P.FullParameter × (ℂ × ℂ) =>
        balancedRadius u.1.val) :=
    (continuous_sqrt.comp (continuous_norm.comp hT))
  exact ((isClosed_eq (continuous_norm.comp hZ) hRadius).inter
    (isClosed_eq (continuous_norm.comp hW) hRadius)).inter
      (isClosed_eq (hZ.mul hW) hT)

/-- On the WHOLE true original physical seam, the two old
marked coordinates are inside the fixed initial compact disk
of radius R0, for EVERY t including zero. -/
theorem OriginalFixedTwoCurvePlumbing.fullPhysicalSeam_bounded
    (u : P.FullParameter × (ℂ × ℂ))
    (hu : u ∈ P.fullPhysicalSeamCoordinates) :
    ‖u.2.1‖ ≤ Real.exp a0 ∧
      ‖u.2.2‖ ≤ Real.exp a0 := by
  have hR := (P.fullRadius_lt_initial u.1).le
  exact ⟨hu.1.trans_le hR,hu.2.1.trans_le hR⟩

/-- The original true physical seam at t=0 can only occur
at the two original marked complex-coordinate origins. -/
theorem OriginalFixedTwoCurvePlumbing.fullPhysicalSeam_zero_iff
    (u : P.FullParameter × (ℂ × ℂ))
    (hu : u ∈ P.fullPhysicalSeamCoordinates)
    (ht : u.1.val = 0) :
    u.2.1 = 0 ∧ u.2.2 = 0 := by
  have hR : balancedRadius u.1.val = 0 := by
    rw [ht]
    simp [balancedRadius]
  have hz : ‖u.2.1‖ = 0 := hu.1.trans hR
  have hw : ‖u.2.2‖ = 0 := hu.2.1.trans hR
  exact ⟨norm_eq_zero.mp hz,norm_eq_zero.mp hw⟩

/-- Full physical seam COORDINATE SUBTYPE, including the
true node at t=0 and all reciprocal balanced pairs at t≠0. -/
abbrev OriginalFixedTwoCurvePlumbing.FullPhysicalSeam :=
  {u : P.FullParameter × (ℂ × ℂ) //
    u ∈ P.fullPhysicalSeamCoordinates}

/-- A truly compact original complex base subset K picks
out exactly the original physical seam coordinates above K. -/
def OriginalFixedTwoCurvePlumbing.fullPhysicalSeamOver
    (D : Set P.FullParameter) :
    Set (P.FullParameter × (ℂ × ℂ)) :=
  {u | u.1 ∈ D ∧ u ∈ P.fullPhysicalSeamCoordinates}

/-- The full physical seam over ANY compact subset of the
unpunctured ORIGINAL complex parameter disk is COMPACT.

The proof uses a uniform radius R0 and closed balanced
seam equations instead of using the noncompact real
angle variable or choosing an independent annulus. -/
theorem OriginalFixedTwoCurvePlumbing.fullPhysicalSeamOver_compact
    (D : Set P.FullParameter)
    (hD : IsCompact D) :
    IsCompact (P.fullPhysicalSeamOver D) := by
  let B : Set ℂ := Metric.closedBall 0 (Real.exp a0)
  have hB : IsCompact B := isCompact_closedBall _ _
  let V : Set (P.FullParameter × (ℂ × ℂ)) :=
    D ×ˢ (B ×ˢ B)
  have hV : IsCompact V := hD.prod (hB.prod hB)
  have hClosed : IsClosed P.fullPhysicalSeamCoordinates :=
    P.fullPhysicalSeamCoordinates_isClosed
  have hSame :
      P.fullPhysicalSeamOver D =
        V ∩ P.fullPhysicalSeamCoordinates := by
    ext u
    constructor
    · intro h
      have hBound := P.fullPhysicalSeam_bounded u h.2
      refine ⟨?_,h.2⟩
      exact ⟨h.1,
        ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using
            hBound.1,
          by simpa only [Metric.mem_closedBall,dist_zero_right] using
            hBound.2⟩⟩
    · intro h
      exact ⟨h.1.1,h.2⟩
  rw [hSame]
  exact hV.inter_right hClosed

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
