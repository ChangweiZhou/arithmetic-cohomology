module

public import RequestProject.Jorgenson.ForwardSpinAssociatedFiberModule
public import RequestProject.Jorgenson.ForwardSpinAssociatedBundleTrivialization
public import Mathlib.Data.Bundle
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Maps.Basic

/-!
# Jorgenson J09d2c5 — the actual original sign quotient as a dependent bundle total

The true physical double cover, associated deck-sign quotient and
canonical quotient topology were already constructed independently:

  X_c → B = ℂ/(ℤ+τℤ),
  E_c = (X_c × ℂ)/((x,v) ~ (x+δ,-v)),
  π : E_c → B.

For every original base point y, the old source constructs the
actual fibre E_c,y := {t : E_c // π(t)=y}, and proves that it is a
one-dimensional complex vector space. The missing Mathlib interface
is the genuine dependent total space

  Bundle.TotalSpace ℂ (fun y => E_c,y).

This module identifies the two total spaces by an explicit
bijective map, NOT an abstract Hilbert-space replacement:

  ⟨y, ⟨t, π(t)=y⟩⟩  ↔  t.

It places the INDUCED topology of the original independently
constructed E_c on that dependent total space. As a result the
identification is a genuine Homeomorph. For every base point,
the inclusion of the original associated fibre into that total
space is a topological EMBEDDING, not merely a set-theoretic
bijection. These are the precise inputs required for the global
Mathlib FiberBundle instance.

None of this claims a holomorphic structure or a closed dbar.
No Lean/Lake build, tests, CI, Actions or new branch;
UNCOMPILED source-level theorem candidates only.
-/

@[expose] public noncomputable section

open Topology Bundle

namespace ArithCoh.Jorgenson.ForwardFlatTorus

instance originalSpinAssociatedFiberTopology
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    TopologicalSpace (OriginalSpinAssociatedFiber c a b hb y) :=
  inferInstanceAs (TopologicalSpace {t : OriginalSpinAssociatedTotal c a b hb //
    originalSpinAssociatedProjection c a b hb t = y})

/-- The ORIGINAL dependent total space over B with actual
sign-associated geometric fibres, not a trivial `B × ℂ`
replacement. -/
abbrev OriginalSpinDependentTotal
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :=
  Bundle.TotalSpace ℂ (OriginalSpinAssociatedFiber c a b hb)

/-- Map from the ACTUAL dependent total to the independently
constructed original geometric sign-quotient total E_c. -/
def originalSpinDependentTotalToAssociated
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalSpinDependentTotal c a b hb →
      OriginalSpinAssociatedTotal c a b hb :=
  fun p => p.snd.val

/-- The old actual quotient total space and its literal
base-indexed fibre presentation are in bijection with no choice
of local frame or global physical covering lift. -/
def originalSpinDependentTotalEquiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalSpinDependentTotal c a b hb ≃
      OriginalSpinAssociatedTotal c a b hb where
  toFun := originalSpinDependentTotalToAssociated c a b hb
  invFun t := ⟨originalSpinAssociatedProjection c a b hb t,⟨t,rfl⟩⟩
  left_inv := by
    rintro ⟨y,⟨t,ht⟩⟩
    change (⟨originalSpinAssociatedProjection c a b hb t,⟨t,rfl⟩⟩ :
      OriginalSpinDependentTotal c a b hb) = ⟨y,⟨t,ht⟩⟩
    cases ht
    rfl
  right_inv := by
    intro t
    rfl

/-- The dependent total carries the topology pulled back from
the ACTUAL physical-cover sign quotient E_c, not a newly imposed
trivial-bundle product topology. -/
noncomputable instance originalSpinDependentTotalTopology
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    TopologicalSpace (OriginalSpinDependentTotal c a b hb) :=
  TopologicalSpace.induced
    (originalSpinDependentTotalToAssociated c a b hb) inferInstance

/-- This is now a genuine HOMEOMORPHISM between the actual
physical-cover sign quotient and the Mathlib dependent
`Bundle.TotalSpace`. Its inverse is continuous by the
transported topology, not by an arbitrary metric assumption. -/
noncomputable def originalSpinDependentTotalHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalSpinDependentTotal c a b hb ≃ₜ
      OriginalSpinAssociatedTotal c a b hb :=
  (originalSpinDependentTotalEquiv c a b hb).toHomeomorphOfIsInducing
      (IsInducing.induced
        (originalSpinDependentTotalToAssociated c a b hb))

/-- The bundle projection is the GENUINE original base
projection after transporting to the geometric associated
total-space quotient. -/
theorem originalSpinDependentTotal_projection
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : OriginalSpinDependentTotal c a b hb) :
    originalSpinAssociatedProjection c a b hb
      (originalSpinDependentTotalHomeomorph c a b hb p) =
        Bundle.TotalSpace.proj p := by
  rcases p with ⟨y,⟨t,ht⟩⟩
  change originalSpinAssociatedProjection c a b hb t = y
  exact ht

/-- For each fixed ORIGINAL base point, insertion of its
true one-dimensional complex fibre into the dependent total
space is an INDUCING topological map. This is a nontrivial
Mathlib FiberBundle field, proved from the real physical
quotient topology and its genuine subtype fibres. -/
theorem originalSpinDependentTotal_fibre_isInducing
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    IsInducing
      (Bundle.TotalSpace.mk y :
        OriginalSpinAssociatedFiber c a b hb y →
          OriginalSpinDependentTotal c a b hb) := by
  let E := originalSpinDependentTotalHomeomorph c a b hb
  have hcomp : IsInducing
      (E ∘ (Bundle.TotalSpace.mk y :
        OriginalSpinAssociatedFiber c a b hb y →
          OriginalSpinDependentTotal c a b hb)) := by
    change IsInducing
      (fun x : OriginalSpinAssociatedFiber c a b hb y =>
        (x.val : OriginalSpinAssociatedTotal c a b hb))
    exact IsInducing.subtypeVal
  exact E.isInducing.of_comp_iff.mp hcomp

/-- The natural projection from the true original sign-dependent
total space to the old complex-period elliptic base is
CONTINUOUS, again independent of any global bundle-field axiom. -/
theorem originalSpinDependentTotal_projection_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Continuous
      (Bundle.TotalSpace.proj :
        OriginalSpinDependentTotal c a b hb →
        OriginalSpinGeometricBase a b hb) := by
  have h := (originalSpinAssociatedProjection_continuous c a b hb).comp (originalSpinDependentTotalHomeomorph c a b hb).continuous
  simpa only [Function.comp_def, originalSpinDependentTotal_projection] using h

end ArithCoh.Jorgenson.ForwardFlatTorus
