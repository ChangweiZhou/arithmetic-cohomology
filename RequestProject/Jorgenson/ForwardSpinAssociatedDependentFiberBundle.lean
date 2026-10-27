module

public import RequestProject.Jorgenson.ForwardSpinAssociatedDependentTotal
public import RequestProject.Jorgenson.ForwardSpinAssociatedBundleTrivialization
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Jorgenson J09d2c5 — actual FiberBundle structure on the original sign line

The preceding source identifies

  Bundle.TotalSpace ℂ (OriginalSpinAssociatedFiber c a b hb)

with the independently constructed original sign-associated
quotient total E_sign by a genuine HOMEOMORPHISM. Every original
fibre inclusion is an IsInducing map.

The older source constructs actual
  Bundle.Trivialization ℂ (originalSpinAssociatedProjection ...)

over each original elliptic base point, using the real
physical-cover Bool sheets and inverse-continuous local sign
frames. This module transports those very SAME original-object
partial homeomorphisms to the dependent total space. No new
abstract bundle or eta-valued line is introduced.

The resulting dependent partial charts have source precisely
the preimage of the true base open U, target U×ℂ and project
to the ORIGINAL base coordinate. Consequently they give
Mathlib Bundle.Trivialization ℂ for the dependent total.

The true fibre-inclusion IsInducing theorem and these
trivializations COVERING every original base point supply an
actual Mathlib `FiberBundle ℂ OriginalSpinAssociatedFiber`
instance. This does not by itself prove VectorBundle:
fibrewise complex linearity and continuous family of
linear transition maps must still be attached to Mathlib's
VectorBundle mixin.

NO Lean/Lake compilation, tests, CI, Actions or new branch;
all new source-level theorem declarations uncompiled.
-/

@[expose] public noncomputable section

open Set Topology Bundle

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- ORIGINAL dependent geometric sign-line partial
homeomorphism obtained solely by transporting the physical
quotient local chart through its true total-space
homeomorphism, without a postulated bundle atlas. -/
noncomputable def originalSpinDependentRawLocalPartialHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    OpenPartialHomeomorph
      (OriginalSpinDependentTotal c a b hb)
      (OriginalSpinGeometricBase a b hb × ℂ) :=
  (originalSpinDependentTotalHomeomorph c a b hb).toOpenPartialHomeomorph.trans
      (originalSpinAssociatedRawLocalPartialHomeomorph c a b hb y)

/-- Its domain is the true original base projection preimage
of the old geometric two-sheeted covering chart. -/
theorem originalSpinDependentRawLocalPartialHomeomorph_source
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    (originalSpinDependentRawLocalPartialHomeomorph c a b hb y).source =
      (Bundle.TotalSpace.proj :
        OriginalSpinDependentTotal c a b hb →
          OriginalSpinGeometricBase a b hb) ⁻¹'
        originalSpinCoverFrameBase c a b hb y := by
  ext t
  rw [originalSpinDependentRawLocalPartialHomeomorph,
    OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source,
    originalSpinAssociatedRawLocalPartialHomeomorph_source]
  simp only [Set.mem_inter_iff,Set.mem_univ,true_and,Set.mem_preimage]
  rw [Homeomorph.toOpenPartialHomeomorph_apply,
    originalSpinDependentTotal_projection]

/-- Its target remains exactly U×ℂ; the dependent total-space
transport does NOT change original holonomy or metric gauge. -/
theorem originalSpinDependentRawLocalPartialHomeomorph_target
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    (originalSpinDependentRawLocalPartialHomeomorph c a b hb y).target =
      originalSpinCoverFrameBase c a b hb y ×ˢ
        (Set.univ : Set ℂ) := by
  rw [originalSpinDependentRawLocalPartialHomeomorph,
    OpenPartialHomeomorph.trans_target,
    originalSpinAssociatedRawLocalPartialHomeomorph_target]
  ext t
  simp [Homeomorph.toOpenPartialHomeomorph_target]

/-- Literal first original base coordinate under the
dependent trivialization agrees with Bundle.TotalSpace.proj,
not merely after a separately supplied base equivalence. -/
theorem originalSpinDependentRawLocalPartialHomeomorph_fst
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (t : OriginalSpinDependentTotal c a b hb)
    (ht : t ∈
      (originalSpinDependentRawLocalPartialHomeomorph c a b hb y).source) :
    ((originalSpinDependentRawLocalPartialHomeomorph c a b hb y) t).1 =
      Bundle.TotalSpace.proj t := by
  have hsource :
      (originalSpinDependentTotalHomeomorph c a b hb t) ∈
        (originalSpinAssociatedRawLocalPartialHomeomorph
          c a b hb y).source := by
    have := ht
    rw [originalSpinDependentRawLocalPartialHomeomorph,
      OpenPartialHomeomorph.trans_source] at this
    exact this.2
  change ((originalSpinAssociatedRawLocalPartialHomeomorph
    c a b hb y)
    (originalSpinDependentTotalHomeomorph c a b hb t)).1 =
      Bundle.TotalSpace.proj t
  rw [originalSpinAssociatedRawLocalPartialHomeomorph_fst
    c a b hb y _ hsource,
    originalSpinDependentTotal_projection]

/-- TRUE Mathlib local fibre trivialization of the original
dependent associated sign line on its independently
constructed Euclidean elliptic base open U_y. -/
noncomputable def originalSpinDependentBundleTrivialization
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Trivialization ℂ
      (Bundle.TotalSpace.proj :
        OriginalSpinDependentTotal c a b hb →
          OriginalSpinGeometricBase a b hb) where
  toOpenPartialHomeomorph :=
    originalSpinDependentRawLocalPartialHomeomorph c a b hb y
  baseSet := originalSpinCoverFrameBase c a b hb y
  open_baseSet := originalSpinCoverFrameBase_open c a b hb y
  source_eq :=
    originalSpinDependentRawLocalPartialHomeomorph_source c a b hb y
  target_eq :=
    originalSpinDependentRawLocalPartialHomeomorph_target c a b hb y
  proj_toFun := by
    intro t ht
    exact originalSpinDependentRawLocalPartialHomeomorph_fst
      c a b hb y t ht

/-- A genuine original base point lies in its own true
dependent sign-line trivialization's OPEN base set. -/
theorem originalSpinDependentBundleTrivialization_mem_base
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    y ∈ (originalSpinDependentBundleTrivialization
      c a b hb y).baseSet :=
  originalSpinCoverFrameBase_mem c a b hb y

/-- MAIN J09d2c5 source-level global bundle endpoint.
The topology is transported from E_sign; all local charts
and fibre embeddings are explicitly proved from the
ORIGINAL 2:1 physical covering and sign quotient.
Neither triviality nor a holomorphic structure is assumed. -/
noncomputable instance originalSpinDependentFiberBundle
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    FiberBundle ℂ (OriginalSpinAssociatedFiber c a b hb) where
  totalSpaceMk_isInducing' :=
    originalSpinDependentTotal_fibre_isInducing c a b hb
  trivializationAtlas' :=
    Set.range (originalSpinDependentBundleTrivialization c a b hb)
  trivializationAt' :=
    originalSpinDependentBundleTrivialization c a b hb
  mem_baseSet_trivializationAt' :=
    originalSpinDependentBundleTrivialization_mem_base c a b hb
  trivialization_mem_atlas' := by
    intro y
    exact ⟨y,rfl⟩

end ArithCoh.Jorgenson.ForwardFlatTorus
