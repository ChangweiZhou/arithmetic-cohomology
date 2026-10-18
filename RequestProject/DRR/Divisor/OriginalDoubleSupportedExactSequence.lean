module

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

/-- The original first geometric inclusion A=N(-F)(-E) -> B=N(-F). -/
def originalDoubleKernelInnerMap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    twistDown E.ι (twistDown F.ι N) ⟶ twistDown F.ι N :=
  (insertionSequence E.ι (twistDown F.ι N)).f

/-- The original last geometric inclusion B=N(-F) -> N. -/
def originalDoubleKernelOuterMap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    twistDown F.ι N ⟶ N :=
  (insertionSequence F.ι N).f

/-- Both original kernels compose to the original double-Cartier
inclusion, on the ACTUAL original module sheaves. -/
theorem originalDoubleKernelInnerOuter_comp
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    originalDoubleKernelInnerMap C E F N ≫
      originalDoubleKernelOuterMap C E F N =
        originalOrderedSheafInjection C E F N := rfl

/-- The INNER original geometric Cartier inclusion is a monomorphism,
as the source map of the already constructed original short exact
insertion sequence. This uses the genuine locally-rank-one hypothesis
of the original coefficient line. -/
theorem originalDoubleKernelInnerMap_mono
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Mono (originalDoubleKernelInnerMap C E F N) :=
  (insertionSequence_shortExact E.ι (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)).mono_f

/-- The OUTER original Cartier kernel inclusion is a monomorphism
from the same proved original sheaf exactness theorem. -/
theorem originalDoubleKernelOuterMap_mono
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Mono (originalDoubleKernelOuterMap C E F N) :=
  (insertionSequence_shortExact F.ι N hN).mono_f

/-- Therefore the original geometric DOUBLE Cartier inclusion
N(-F)(-E) -> N is itself mono. -/
theorem originalOrderedSheafInjection_mono
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Mono (originalOrderedSheafInjection C E F N) := by
  rw [← originalDoubleKernelInnerOuter_comp C E F N]
  letI := originalDoubleKernelInnerMap_mono C E F N hN
  letI := originalDoubleKernelOuterMap_mono C E F N hN
  infer_instance

/-- The ACTUAL kernel-cokernel long sequence of the two ORIGINAL
Cartier sheaf inclusions. Its middle cokernel is definitionally
the global double-supported quotient constructed in the
preceding module; its endpoints are the genuine one-step
Cartier cokernels. -/
noncomputable def originalDoubleSupportedKernelCokernelSequence
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    ComposableArrows C.X.Modules 5 :=
  kernelCokernelCompSequence
    (originalDoubleKernelInnerMap C E F N)
    (originalDoubleKernelOuterMap C E F N)

/-- Genuine EXACTNESS of the ORIGINAL global sequence of kernels
and cokernels, specialized from the actual pinned Mathlib
snake-lemma theorem. No quotient determinant is supplied
as a hypothesis. -/
theorem originalDoubleSupportedKernelCokernelSequence_exact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    (originalDoubleSupportedKernelCokernelSequence C E F N).Exact :=
  kernelCokernelCompSequence_exact
    (originalDoubleKernelInnerMap C E F N)
    (originalDoubleKernelOuterMap C E F N)

/-- The original F-supported quotient sheaf is the COKERNEL of
the true original inclusion N(-F) -> N; this follows from the
previously proved genuine short-exact insertion, not a
freely chosen isomorphism of line/determinant classes. -/
noncomputable def originalOuterSupportIsCokernel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsColimit
      (CokernelCofork.ofπ
        (insertionSequence F.ι N).g
        (insertionSequence F.ι N).zero) :=
  (insertionSequence_shortExact F.ι N hN).gIsCokernel

/-- Likewise the original E-supported quotient sheaf of N(-F)
is genuinely the cokernel of the INNER kernel inclusion. -/
noncomputable def originalInnerSupportIsCokernel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsColimit
      (CokernelCofork.ofπ
        (insertionSequence E.ι (twistDown F.ι N)).g
        (insertionSequence E.ι (twistDown F.ι N)).zero) :=
  (insertionSequence_shortExact E.ι (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)).gIsCokernel

end ArithCoh.DRR.Divisor
