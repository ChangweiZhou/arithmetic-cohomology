module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Original divisor insertion objects

These are the original pullback/pushforward kernel definitions, extracted unchanged from
`DRR.Divisor.Insertion` so that map-level constructions do not import arithmetic cohomology.
The original module re-exports all three names.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.DRR.Divisor

variable {X D : Scheme.{u}} (ι : D ⟶ X)

/-- **`N(-D)`**: the kernel of the restriction map `N ⟶ ι_* ι^* N`. -/
abbrev twistDown (N : X.Modules) : X.Modules :=
  kernel ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N)

/-- The quotient `ι_* ι^* N`, supported on `D`. -/
abbrev restrictQuot (N : X.Modules) : X.Modules :=
  (Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pullback ι).obj N)

/-- **The insertion sequence** `0 ⟶ N(-D) ⟶ N ⟶ ι_* ι^* N ⟶ 0`: the actual kernel sequence of
the unit of the pullback/pushforward adjunction. -/
abbrev insertionSequence (N : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.kernelSequence ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N)

end ArithCoh.DRR.Divisor
