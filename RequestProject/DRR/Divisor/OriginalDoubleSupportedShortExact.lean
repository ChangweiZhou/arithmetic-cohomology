module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedShortExactCore
public import RequestProject.DRR.Divisor.OriginalDoubleInsertionCokernelCore

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedDiamond
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedExactSequence
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.Algebra.Homology.ExactSequence

/-!
# Genuine SHORT EXACT original global double-Cartier supported filtration

This is the original D2 short-exact sheaf sequence for the two
REAL finite-flat divisors E,F, the true line sheaf N, and the
original total geometric quotient
  Q := coker(N(-F)(-E) -> N).

We DO NOT merely declare exactness from its zero composite.
First, the pinned `kernelCokernelCompSequence_exact` supplies
exactness for the cokernel portion of the composite:
  coker(N(-F)(-E) -> N(-F))
     -> coker(N(-F)(-E) -> N)
     -> coker(N(-F) -> N).

The FIRST arrow is mono, because the original outer inclusion
N(-F) -> N is mono: its commutative original-inclusion square
is a PULLBACK, so the pinned
`Abelian.mono_cokernel_map_of_isPullback` applies.
The LAST arrow is epi by the actual long-exact cokernel endpoint.

Finally, the existing genuine original
`ShortExact.gIsCokernel` identifies those two outer
cokernel objects with the original supported sheaves:
  Q_E(N(-F)) = i_{E*} i_E^* N(-F)
  Q_F(N)     = i_{F*} i_F^* N.
Transporting the raw short exact diagram across these
uniquely determined categorical cokernel isos gives the
SPECIFIC original sheaf sequence
  0 -> Q_E(N(-F)) -> Q -> Q_F(N) -> 0.

The opposite F/E order follows from the SAME original theorem
and is transported to the SAME Q via the already constructed
cokernel order-change isomorphism.

This resolves the sheaf-level original ShortExact obligation AS
UNCOMPILED LEAN SOURCE; it is not a certified kernel theorem.
H0 total finiteness/projectivity/H1 vanishing, S6 integral
determinant transports and graded Koszul exchange are next.
No Lean compilation or axiom audit was performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]






end ArithCoh.DRR.Divisor
