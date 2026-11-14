module

public import RequestProject.Jorgenson.ForwardSpinAssociatedLocalHomeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Tactic.FunProp

/-!
# Genuine ORIGINAL sign-line chart as Mathlib Bundle.Trivialization ℂ π

The preceding source constructs, from actual original geometric
physical double-cover and sign quotient, a HOMEOMORPHISM

  H_y : U_y × ℂ ≃ₜ {t : E_sign // π(t) ∈ U_y},

where U_y is an OPEN original elliptic base neighborhood.
It proves that the inverse is continuous from the *actual*
open quotient map, not from a new topological-bundle axiom.

This module exposes that original sign-line HOMEOMORPHISM to
Mathlib's standard partial-trivialization interface. There is
a canonical OPEN embedding of the restricted associated total
E_sign|U_y into E_sign, and an OPEN embedding of U_y×ℂ
into B×ℂ. Compose their partial-homeomorphism inverses
with H_y.symm to obtain:

  T_y : OpenPartialHomeomorph E_sign (B×ℂ).

Its source is exactly π⁻¹(U_y), its target exactly U_y×ℂ,
and the first coordinate of T_y(t) equals the ORIGINAL
base π(t) for every t in its source.

These facts construct a genuine Mathlib
  Bundle.Trivialization ℂ (originalSpinAssociatedProjection c a b hb),
using the TRUE physical-cover quotient and local frame, not
an abstract conditional bundle construction.

Flat ±1 unitary Čech transitions on these very same charts
were independently constructed in preceding source files.
Producing a canonical FiberBundle instance with its
base-dependent complex module operations and holomorphic
charts is the next original-object step, not postulated here.

No Lean/Lake compilation, no CI, no new branch.
All declarations are uncompiled source-level candidates.
-/

@[expose] public noncomputable section

open Set Topology Bundle

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The subset of original associated sign-line total space
over its TRUE local original elliptic base open neighborhood. -/
theorem originalSpinAssociatedLocalTotal_isOpen
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    IsOpen {t : OriginalSpinAssociatedTotal c a b hb |
      originalSpinAssociatedProjection c a b hb t ∈
        originalSpinCoverFrameBase c a b hb y} :=
  (originalSpinCoverFrameBase_open c a b hb y).preimage
    (originalSpinAssociatedProjection_continuous c a b hb)

/-- The ORIGINAL associated line restricts to a true nonempty
open total neighborhood, because its first covering sheet
contains the original chosen base point and complex zero. -/
theorem originalSpinAssociatedLocalTotal_nonempty
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Nonempty (OriginalSpinAssociatedLocalTotal c a b hb y) := by
  let z : {z : OriginalSpinGeometricBase a b hb //
    z ∈ originalSpinCoverFrameBase c a b hb y} :=
    ⟨y,originalSpinCoverFrameBase_mem c a b hb y⟩
  exact ⟨originalSpinAssociatedLocalFrameHomeomorph c a b hb y
    (z,(0:ℂ))⟩

/-- The inverse of the ORIGINAL H_y is an OPEN partial
homeomorphism from the whole associated sign total E_c
to the ordinary original-base product B×ℂ. On the actual
local domain it is the genuine continuous inverse-frame
coordinate supplied by the preceding SOURCE theorem.

Composition is:
  E_c --inverse(open inclusion)--> E_c|U_y
      --H_y.symm--> U_y×ℂ
      --open inclusion--> B×ℂ.
No global set-theoretic section or artificial Hilbert isometry.
-/
noncomputable def originalSpinAssociatedRawLocalPartialHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    OpenPartialHomeomorph
      (OriginalSpinAssociatedTotal c a b hb)
      (OriginalSpinGeometricBase a b hb × ℂ) := by
  letI : Nonempty (OriginalSpinAssociatedLocalTotal c a b hb y) :=
    originalSpinAssociatedLocalTotal_nonempty c a b hb y
  letI : Nonempty ({z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb y} × ℂ) :=
    ⟨(⟨y,originalSpinCoverFrameBase_mem c a b hb y⟩,(0:ℂ))⟩
  let eTotal :
      OpenPartialHomeomorph
        (OriginalSpinAssociatedLocalTotal c a b hb y)
        (OriginalSpinAssociatedTotal c a b hb) :=
    ((originalSpinAssociatedLocalTotal_isOpen c a b hb y).isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val
  let eFrame :
      OpenPartialHomeomorph
        (OriginalSpinAssociatedLocalTotal c a b hb y)
        ({z : OriginalSpinGeometricBase a b hb //
          z ∈ originalSpinCoverFrameBase c a b hb y} × ℂ) :=
    (originalSpinAssociatedLocalFrameHomeomorph c a b hb y).symm.toOpenPartialHomeomorph
  let eBase :
      OpenPartialHomeomorph
        ({z : OriginalSpinGeometricBase a b hb //
          z ∈ originalSpinCoverFrameBase c a b hb y} × ℂ)
        (OriginalSpinGeometricBase a b hb × ℂ) :=
    (((originalSpinCoverFrameBase_open c a b hb y).isOpenEmbedding_subtypeVal).prodMap
        (Topology.IsOpenEmbedding.id)).toOpenPartialHomeomorph
      (Prod.map Subtype.val id)
  exact (eTotal.symm.trans eFrame).trans eBase

/-- The REAL associated-line partial chart has source EXACTLY
the preimage of the old ORIGINAL base open neighborhood. -/
theorem originalSpinAssociatedRawLocalPartialHomeomorph_source
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    (originalSpinAssociatedRawLocalPartialHomeomorph c a b hb y).source =
      originalSpinAssociatedProjection c a b hb ⁻¹'
        originalSpinCoverFrameBase c a b hb y := by
  ext t
  simp [originalSpinAssociatedRawLocalPartialHomeomorph,
    OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Homeomorph.toOpenPartialHomeomorph_source,
    originalSpinAssociatedLocalTotal_isOpen]
  constructor
  · rintro ⟨u, rfl⟩
    exact u.property
  · intro h
    exact ⟨⟨t, h⟩, rfl⟩

/-- The original sign-line partial frame's target is exactly
the product of its old original base open with ALL ℂ fibres. -/
theorem originalSpinAssociatedRawLocalPartialHomeomorph_target
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    (originalSpinAssociatedRawLocalPartialHomeomorph c a b hb y).target =
      originalSpinCoverFrameBase c a b hb y ×ˢ (Set.univ : Set ℂ) := by
  ext p
  simp [originalSpinAssociatedRawLocalPartialHomeomorph,
    OpenPartialHomeomorph.trans_target,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Homeomorph.toOpenPartialHomeomorph_target]

/-- Original complex elliptic base projection is UNCHANGED by
the actual geometric sign-line partial chart. The first
coordinate is never a Fourier or arbitrary model base. -/
theorem originalSpinAssociatedRawLocalPartialHomeomorph_fst
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb)
    (t : OriginalSpinAssociatedTotal c a b hb)
    (ht : t ∈
      (originalSpinAssociatedRawLocalPartialHomeomorph c a b hb y).source) :
    ((originalSpinAssociatedRawLocalPartialHomeomorph c a b hb y) t).1 =
      originalSpinAssociatedProjection c a b hb t := by
  have hb' : originalSpinAssociatedProjection c a b hb t ∈
      originalSpinCoverFrameBase c a b hb y := by
    rwa [originalSpinAssociatedRawLocalPartialHomeomorph_source] at ht
  let E := originalSpinAssociatedLocalFrameHomeomorph c a b hb y
  have hframe := originalSpinAssociatedLocalFrameHomeomorph_over c a b hb y
    (E.symm ⟨t,hb'⟩)
  have h := E.apply_symm_apply ⟨t,hb'⟩
  have hbase := congrArg
    (fun z : OriginalSpinAssociatedLocalTotal c a b hb y =>
      originalSpinAssociatedProjection c a b hb z.val) h
  letI : Nonempty {t : OriginalSpinAssociatedTotal c a b hb //
      originalSpinAssociatedProjection c a b hb t ∈
        originalSpinCoverFrameBase c a b hb y} := ⟨⟨t, hb'⟩⟩
  have key : ((originalSpinAssociatedLocalTotal_isOpen c a b hb
      y).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        (Subtype.val : OriginalSpinAssociatedLocalTotal c a b hb y → _)).symm t =
      (⟨t, hb'⟩ : OriginalSpinAssociatedLocalTotal c a b hb y) :=
    by
      have hl := ((originalSpinAssociatedLocalTotal_isOpen c a b hb
        y).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
          (Subtype.val : OriginalSpinAssociatedLocalTotal c a b hb y → _)).left_inv
            (x := (⟨t, hb'⟩ : OriginalSpinAssociatedLocalTotal c a b hb y))
            (Set.mem_univ _)
      exact hl
  simp [originalSpinAssociatedRawLocalPartialHomeomorph]
  rw [key]
  exact hframe.symm.trans hbase

/-- MAIN Mathlib geometric object: an ACTUAL original elliptic
sign-line bundle trivialization with fibre ℂ over each of the
previously constructed original base open sets. All five
fields are derived from physical double-cover quotient geometry,
open partial homeomorphism and the proved base projection.
The global FiberBundle instance is a separate consumer. -/
noncomputable def originalSpinAssociatedBundleTrivialization
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Trivialization ℂ (originalSpinAssociatedProjection c a b hb) where
  toOpenPartialHomeomorph :=
    originalSpinAssociatedRawLocalPartialHomeomorph c a b hb y
  baseSet := originalSpinCoverFrameBase c a b hb y
  open_baseSet := originalSpinCoverFrameBase_open c a b hb y
  source_eq :=
    originalSpinAssociatedRawLocalPartialHomeomorph_source c a b hb y
  target_eq :=
    originalSpinAssociatedRawLocalPartialHomeomorph_target c a b hb y
  proj_toFun := by
    intro t ht
    exact originalSpinAssociatedRawLocalPartialHomeomorph_fst
      c a b hb y t ht

theorem originalSpinAssociatedBundleTrivialization_covers
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    y ∈ (originalSpinAssociatedBundleTrivialization c a b hb y).baseSet :=
  originalSpinCoverFrameBase_mem c a b hb y

end ArithCoh.Jorgenson.ForwardFlatTorus
