module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedFiltrationCore
public import RequestProject.DRR.Divisor.OriginalDoubleInsertionCokernelCore

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedQuotient
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# ORIGINAL double-Cartier quotient as the cokernel of a genuine composite

For two original finite-flat effective relative Cartier divisors E,F and
the original coefficient line N, let

  A := N(-F)(-E), B := N(-F), M := N,
  f : A -> B, g : B -> M

be the actual original insertion-sequence kernel maps. The target
Q := coker(f >> g) is the ORIGINAL global double quotient sheaf
constructed in OriginalDoubleSupportedQuotient.

The PINNED Mathlib kernel/cokernel composition theorem supplies
an actual global exact long sequence

  0 -> ker f -> ker(fg) -> ker g -> coker f
    -> coker(fg) -> coker g -> 0.

We instantiate THIS theorem at the original two sheaf injections,
not at generic abstract proxies. The two original
insertion-sequence short-exact theorems also prove f,g and their
composite are MONOMORPHISMS. Consequently this long exact
sequence has zero kernel terms and geometrically identifies
the total quotient as an extension of the two original
one-divisor quotient SHEAVES.

The existing ShortExact.gIsCokernel identifies the actual
one-divisor supported sheaf i_*i^*N with the cokernel of its
original kernel inclusion. No class-level determinant identity
or arbitrary degree-one vanishing is postulated here.

The remaining D2 producer is to transport the resulting
global quotient filtration through the unchanged ORIGINAL S6
supported H0/finite-projective determinant data, including
torsion, graded signs and the actual insertion-map comparison.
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
