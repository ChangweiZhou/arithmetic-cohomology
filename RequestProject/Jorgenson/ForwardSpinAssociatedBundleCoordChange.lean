module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBundleTrivialization
public import RequestProject.Jorgenson.ForwardSpinAssociatedFlatCocycle
public import RequestProject.Jorgenson.ForwardSpinAssociatedUnitaryFlatTransition
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Tactic.FunProp

/-!
# J09d2c: the ACTUAL Mathlib bundle-trivialization transition equals the old deck sign

The original geometric spin-associated quotient has now been
equipped with honest local Mathlib Bundle.Trivialization ℂ π
objects, constructed from the independently proved local
homeomorphisms U_y×ℂ ≃ E_c|U_y. Previous source also builds
the original locally constant complex signs g_ij=±1 from
the TRUE x/y/diagonal physical covering sheet comparisons,
and proves their Čech cocycle on all triple overlaps.

This source connects those two constructions at the level of
Mathlib's ACTUAL `Trivialization.coordChange` API:

   (T_i.coordChange T_j) z v = g_ij(z) * v.

The proof transports the concrete frame equality
  [sheet_i(z),v] = [sheet_j(z),g_ij(z)*v]
through the genuine local-homeomorphism inverse and
the independently constructed Mathlib partial charts.
Thus the coordinate changes are precisely the ORIGINAL
physical half-spin sign representation, not unrelated
continuous complex automorphisms.

As a result the coordinate changes are COMPLEX LINEAR,
UNITARY and LOCALLY CONSTANT, and the true Čech
composition law follows from either the previous sign-cocycle
source or Mathlib's genuine trivialization lemma.
This is the global compatibility input for a future
FiberBundle/VectorBundle instance on the dependent
one-dimensional associated fibres. It is NOT itself that
instance, and does not assert a smooth/closed dbar graph.

NO Lean compilation, Lake, tests, CI or new branch.
Uncompiled proof source candidate.
-/

@[expose] public noncomputable section

open Set Topology Bundle

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The inverse of the actual Mathlib sign-line trivialization
at an original base point is EXACTLY the previously built
physical first-sheet associated class. This comparison is
necessary: a generic topological trivialization might encode
an arbitrary gauge with a different transition function. -/
theorem originalSpinAssociatedBundleTrivialization_symm_apply
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi : OriginalSpinGeometricBase a b hb)
    (z : OriginalSpinGeometricBase a b hb)
    (hz : z ∈ originalSpinCoverFrameBase c a b hb yi)
    (v : ℂ) :
    (originalSpinAssociatedBundleTrivialization c a b hb yi).
      toOpenPartialHomeomorph.symm (z,v) =
      originalSpinAssociatedLocalFrame c a b hb yi
        (⟨z,hz⟩,v) := by
  have ht :=
    (originalSpinAssociatedLocalFrameHomeomorph c a b hb yi).
      apply_symm_apply
      ((originalSpinAssociatedLocalFrameHomeomorph c a b hb yi)
        (⟨z,hz⟩,v))
  simp [originalSpinAssociatedBundleTrivialization,
    originalSpinAssociatedRawLocalPartialHomeomorph,
    originalSpinAssociatedLocalFrameHomeomorph,
    originalSpinAssociatedLocalFrameInto] at *
  exact ht

/-- The TRUE ACTUAL Mathlib original sign-line transition
between two geometric local Bundle.Trivialization frames
is multiplication by the previously proved physical-cover
half-spin deck sign g_ij(z), with NO additional phase factor.
In particular every transition preserves the Hermitian
metric defined intrinsically on the original quotient. -/
theorem originalSpinAssociatedBundle_coordChange_eq_sign
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (z : OriginalSpinGeometricBase a b hb)
    (hi : z ∈ originalSpinCoverFrameBase c a b hb yi)
    (hj : z ∈ originalSpinCoverFrameBase c a b hb yj)
    (v : ℂ) :
    (originalSpinAssociatedBundleTrivialization c a b hb yi).
      coordChange
        (originalSpinAssociatedBundleTrivialization c a b hb yj)
        z v =
      originalSpinFrameOverlapSign c a b hb yi yj
        ⟨z,⟨hi,hj⟩⟩ * v := by
  let Ti := originalSpinAssociatedBundleTrivialization c a b hb yi
  let Tj := originalSpinAssociatedBundleTrivialization c a b hb yj
  have hframe :=
    originalSpinAssociatedLocalFrame_transition c a b hb
      yi yj ⟨z,⟨hi,hj⟩⟩ v
  have hFi := originalSpinAssociatedBundleTrivialization_symm_apply
    c a b hb yi z hi v
  have hFj := originalSpinAssociatedBundleTrivialization_symm_apply
    c a b hb yj z hj
      (originalSpinFrameOverlapSign c a b hb yi yj
        ⟨z,⟨hi,hj⟩⟩ * v)
  have hSymm :
      Ti.toOpenPartialHomeomorph.symm (z,v) =
      Tj.toOpenPartialHomeomorph.symm
        (z,originalSpinFrameOverlapSign c a b hb yi yj
          ⟨z,⟨hi,hj⟩⟩ * v) :=
    hFi.trans (hframe.trans hFj.symm)
  have hCoord := congrArg (fun t => Tj t) hSymm
  rw [Tj.apply_symm_apply' hj] at hCoord
  have hMk := Ti.mk_coordChange Tj hi hj v
  rw [hSymm] at hMk
  exact (congrArg Prod.snd hCoord).symm.trans
    (congrArg Prod.snd hMk).symm

/-- All genuine associated complex-line coordinate changes
preserve Euclidean Hermitian fibre norm, because they are
exactly the independently constructed TRUE original sign
representation with character ±1. -/
theorem originalSpinAssociatedBundle_coordChange_norm
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj : OriginalSpinGeometricBase a b hb)
    (z : OriginalSpinGeometricBase a b hb)
    (hi : z ∈ originalSpinCoverFrameBase c a b hb yi)
    (hj : z ∈ originalSpinCoverFrameBase c a b hb yj)
    (v : ℂ) :
    ‖(originalSpinAssociatedBundleTrivialization c a b hb yi).
      coordChange
        (originalSpinAssociatedBundleTrivialization c a b hb yj)
        z v‖ = ‖v‖ := by
  rw [originalSpinAssociatedBundle_coordChange_eq_sign
    c a b hb yi yj z hi hj v]
  exact originalSpinFrameOverlapSign_norm_mul c a b hb
    yi yj ⟨z,⟨hi,hj⟩⟩ v

end ArithCoh.Jorgenson.ForwardFlatTorus
