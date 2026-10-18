module

public import RequestProject.Jorgenson.ForwardSpinAssociatedFiberLinearity
public import RequestProject.Jorgenson.ForwardSpinAssociatedDependentFiberBundle
public import RequestProject.Jorgenson.ForwardSpinAssociatedBundleCoordChange
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Jorgenson J09d2c5 — the global dependent spin sign-line charts are COMPLEX LINEAR

The old original sign-associated quotient has a dependent
Mathlib FiberBundle instance whose topology comes from the
actual physical cover and original complex-period base.
Every associated fibre was given its intrinsic complex
one-dimensional module structure in the previous source,
independent of physical-sheet choices up to linear -identity.

This source relates the dependent local trivialization
T_i : E_y → ℂ to the ACTUAL original first covering-sheet
coordinate at that very point. The inverse chart on
ℂ is the previously constructed genuine LINEAR equivalence

    v ↦ [sheet_false(y),v].

The identity of the two maps is proved by the actual
local-frame inverse equation, not installed as a new
`Trivialization.IsLinear` hypothesis. In particular
the linearity of T_i follows by inverse of the true
original associated-fibre linear equivalence.

This produces `Bundle.Trivialization.IsLinear ℂ` for
the whole original atlas used by the dependent
FiberBundle instance. The next source handles the
remaining Mathlib VectorBundle condition: continuity
of the coordinate changes into ℂ →L[ℂ] ℂ on true chart
overlaps. This source does NOT construct a closed
spin dbar/adjoint or a Quillen norm.

NO Lean/Lake compilation, tests, CI or new branch;
uncompiled proof candidates only.
-/

@[expose] public noncomputable section

open Bundle Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The genuine local physical-cover lift at an original
base point z, obtained from the old real Bool covering
trivialization over the open chart of centre y. -/
noncomputable def originalSpinLocalLiftAt
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y z : OriginalSpinGeometricBase a b hb)
    (hz : z ∈ originalSpinCoverFrameBase c a b hb y) :
    OriginalSpinPhysicalCover c a b hb :=
  originalSpinPhysicalLocalSheet c a b hb y false ⟨z,hz⟩

theorem originalSpinLocalLiftAt_over
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y z : OriginalSpinGeometricBase a b hb)
    (hz : z ∈ originalSpinCoverFrameBase c a b hb y) :
    originalCoverPhysicalToBaseHom c a b hb
      (originalSpinLocalLiftAt c a b hb y z hz) = z :=
  originalSpinPhysicalLocalSheet_over c a b hb y false ⟨z,hz⟩

/-- The original local physical lift gives an ACTUAL
linear equivalence ℂ ≃ₗ[ℂ] E_z of the true associated
fibre over z, not a Fourier coefficient carrier. -/
noncomputable def originalSpinLocalLiftLinearEquiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y z : OriginalSpinGeometricBase a b hb)
    (hz : z ∈ originalSpinCoverFrameBase c a b hb y) :
    ℂ ≃ₗ[ℂ] OriginalSpinAssociatedFiber c a b hb z :=
  originalSpinAssociatedFiberLinearEquivAtLift c a b hb z
    (originalSpinLocalLiftAt c a b hb y z hz)
    (originalSpinLocalLiftAt_over c a b hb y z hz)

/-- Applying the ACTUAL dependent Mathlib local
trivialization to a complex coordinate represented
in the ORIGINAL physical first covering sheet returns
that same scalar coordinate, with NO holonomy factor. -/
theorem originalSpinDependentChart_localLift_apply
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y z : OriginalSpinGeometricBase a b hb)
    (hz : z ∈ originalSpinCoverFrameBase c a b hb y)
    (v : ℂ) :
    ((originalSpinDependentBundleTrivialization c a b hb y)
      (⟨z,originalSpinLocalLiftLinearEquiv c a b hb y z hz v⟩ :
        OriginalSpinDependentTotal c a b hb)).2 = v := by
  have hframe :=
    originalSpinAssociatedBundleTrivialization_symm_apply
      c a b hb y z hz v
  have ht :=
    (originalSpinAssociatedBundleTrivialization c a b hb y).
      apply_symm_apply' (x := v) hz
  rw [hframe] at ht
  have hs := congrArg Prod.snd ht
  change ((originalSpinAssociatedBundleTrivialization c a b hb y)
    (originalSpinAssociatedLocalFrame c a b hb y (⟨z,hz⟩,v))).2 = v
      at hs
  convert hs using 1

/-- Every geometric fibre coordinate T_i|E_z is precisely the
inverse of the genuine original physical-cover LINEAR
equivalence `v↦[sheet_false(z),v]`. This is the exact
identity needed to prove the old Mathlib charts are linear. -/
theorem originalSpinDependentChart_fibre_eq_linear
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y z : OriginalSpinGeometricBase a b hb)
    (hz : z ∈ originalSpinCoverFrameBase c a b hb y)
    (u : OriginalSpinAssociatedFiber c a b hb z) :
    ((originalSpinDependentBundleTrivialization c a b hb y)
      (⟨z,u⟩ : OriginalSpinDependentTotal c a b hb)).2 =
      (originalSpinLocalLiftLinearEquiv c a b hb y z hz).symm u := by
  let L := originalSpinLocalLiftLinearEquiv c a b hb y z hz
  have h := originalSpinDependentChart_localLift_apply c a b hb
    y z hz (L.symm u)
  rw [L.apply_symm_apply] at h
  exact h

/-- Every actually constructed dependent sign-line local
trivialization is COMPLEX-LINEAR on its genuine
one-dimensional associated fibres. The proof uses the
new exact local-coordinate equality with L.symm. -/
noncomputable instance originalSpinDependentTrivialization_isLinear
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    (originalSpinDependentBundleTrivialization c a b hb y).
      IsLinear ℂ where
  linear := by
    intro z hz
    let L := originalSpinLocalLiftLinearEquiv c a b hb y z hz
    refine ⟨?_,?_⟩
    · intro u v
      rw [originalSpinDependentChart_fibre_eq_linear
        c a b hb y z hz (u+v)]
      rw [originalSpinDependentChart_fibre_eq_linear
        c a b hb y z hz u,
        originalSpinDependentChart_fibre_eq_linear
        c a b hb y z hz v]
      exact L.symm.map_add u v
    · intro r u
      rw [originalSpinDependentChart_fibre_eq_linear
        c a b hb y z hz (r • u)]
      rw [originalSpinDependentChart_fibre_eq_linear
        c a b hb y z hz u]
      exact L.symm.map_smul r u

end ArithCoh.Jorgenson.ForwardFlatTorus
