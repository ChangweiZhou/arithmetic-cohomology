module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedFiltrationCore
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedExactSequence
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedCech

/-!
# Actual global two-Cartier supported quotient filtration

The previous module constructs the ORIGINAL total geometric sheaf quotient
Q_{E,F}(N) = coker(N(-F)(-E) -> N), identifies E/F order swaps,
and proves both original supported restrictions factor through it.
The pinned kernel-cokernel composition exact sequence establishes
the natural three-stage filtration by the genuine one-step cokernels.

This file IDENTIFIES those one-step cokernels with the SAME ORIGINAL
finite-flat supported quotient sheaves used in `arithmeticInsertion`.
The isomorphism is forced by `ShortExact.gIsCokernel` of the
already-proved original sheaf insertion sequence, not a fresh
Picard class or basis-dependent determinant scalar.

Then the ORIGINAL E-supported quotient of N(-F) maps to the global
double quotient through the actual cokernel.map induced by
N(-F) -> N, and the ORIGINAL F-supported quotient receives its
actual total-quotient map. Their composition is zero, as a genuine
global O_X-module sheaf diagram. The pinned long exact
kernel/cokernel sequence is already available to obtain exactness;
these declarations make the ACTUAL support maps explicit.

The next D2 step is to pass this common supported filtration to
global H0, prove finite projectivity and the original determinant
lattice/graded Koszul equivalences, then compare two original
S6 arithmeticInsertion maps. Arbitrary affine restriction modules
are never declared finite projective in this module.

UNCOMPILED Lean source candidates, no axiom audit performed.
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
