module

public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.RelativeCanonical.ConormalFinite
public import RequestProject.RelativeCanonical.ConormalSheaf
public import RequestProject.RelativeCanonical.ListConormalBasis
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import RequestProject.RelativeCanonical.LCIAtlasCore
public import RequestProject.RelativeCanonical.RegularImmersionConormalChartsCore

/-!
# Honest regular-immersion charts for an arithmetic surface

The refinement contains equations for the kernel of the actual closed embedding,
not a purported canonical bundle or a cohomological duality assumption. The
weaker projective-flat geometry is unchanged. Empty inverse images are allowed,
so weak regularity is the appropriate chartwise condition.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
namespace ArithCoh.RelativeCanonical

universe u

namespace RegularImmersionAtlas
variable {X Y : Scheme.{u}} {i : X ⟶ Y} {c : ℕ}
  (A : RegularImmersionAtlas i c)

/-- Finite local equations give finite actual conormal modules. -/
theorem conormal_finite (j : A.ι) :
    Module.Finite (Γ(Y, A.U j) ⧸ A.ideal j) (A.conormal j) := by
  apply conormal_finite_of_fg
  rw [ideal, ← A.generates j]
  exact Submodule.fg_span (List.finite_toSet (A.equations j))

variable [IsClosedImmersion i]

@[simp] theorem quotientRingEquiv_mk (j : A.ι) (a : Γ(Y, A.U j)) :
    A.quotientRingEquiv j (Ideal.Quotient.mk _ a) = (i.app (A.U j)).hom a :=
  RingHom.quotientKerEquivOfSurjective_apply_mk _ _

end RegularImmersionAtlas

namespace LCIProjectiveFlatRelativeCurve
variable {K : Type} [Field K] [NumberField K]

/-- The conormal sheaf of the refined arithmetic surface's actual embedding. -/
def conormalSheaf (C : LCIProjectiveFlatRelativeCurve K) : C.X.Modules :=
  immersionConormalSheaf C.embedding

/-- Positivity is a consequence of the recorded geometric codimension relation. -/
theorem dimension_pos (C : LCIProjectiveFlatRelativeCurve K) : 0 < C.dimension := by
  rw [← C.codimension_add_one]
  exact Nat.zero_lt_succ _

end LCIProjectiveFlatRelativeCurve

end ArithCoh.RelativeCanonical
