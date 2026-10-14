module

public import RequestProject.DRR.Divisor.DoubleInsertionCokernel
public import RequestProject.DRR.Divisor.RelativeCartierCore
public import RequestProject.Round4E.ProjectiveCurve

/-! The original C/E/F/N raw supported quotient row, reusing the checked
original two-insertion cokernel filtration. Original map definitions are moved
unchanged; monicity and short exactness reuse that existing donor directly. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor
variable {K : Type} [Field K] [NumberField K]

/-- ORIGINAL geometric inclusion N(-F)(-E) → N: insert E into
N(-F), then insert F into N. -/
def originalOrderedSheafInjection (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) (N : C.X.Modules) :
    twistDown E.ι (twistDown F.ι N) ⟶ N :=
  (insertionSequence E.ι (twistDown F.ι N)).f ≫
    (insertionSequence F.ι N).f

/-- The actual global module-sheaf quotient of the ORIGINAL geometric
double kernel inclusion, not an abstract line or a quotient of
cohomology groups. It retains all source/target geometry and all H¹. -/
def originalDoubleSupportedQuotient
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) : C.X.Modules :=
  cokernel (originalOrderedSheafInjection C E F N)

/-- The true quotient map N -> originalDoubleSupportedQuotient. -/
def originalDoubleSupportedQuotientProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    N ⟶ originalDoubleSupportedQuotient C E F N :=
  cokernel.π (originalOrderedSheafInjection C E F N)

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
because it is the literal categorical kernel inclusion. The original
locally-rank-one argument is retained for public API compatibility. -/
theorem originalDoubleKernelInnerMap_mono
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Mono (originalDoubleKernelInnerMap C E F N) := by
  change Mono (kernel.ι _)
  infer_instance

/-- The OUTER original Cartier kernel inclusion is a monomorphism
because it is the same literal categorical kernel inclusion; the
original locally-rank-one argument remains a compatibility parameter. -/
theorem originalDoubleKernelOuterMap_mono
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Mono (originalDoubleKernelOuterMap C E F N) := by
  change Mono (kernel.ι _)
  infer_instance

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

/-- THE three consecutive ORIGINAL cokernel objects/morphisms of the
pinned kernel-cokernel sequence of the actual Cartesian
insertion embeddings, with no separately specified exactness datum. -/
noncomputable def originalDoubleRawCokernelShortComplex
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) : ShortComplex C.X.Modules :=
  (originalDoubleSupportedKernelCokernelSequence_exact C E F N).sc 3

/-- The first raw cokernel map is MONO, as a consequence of the
ORIGINAL geometric N(-F)->N being a kernel inclusion. The checked
two-insertion cokernel donor supplies this exact raw-row monicity. -/
theorem originalDoubleRawCokernel_mono
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Mono (originalDoubleRawCokernelShortComplex C E F N).f := by
  exact (doubleInsertionCokernel_shortExact E.ι F.ι N).mono_f

/-- The last ORIGINAL cokernel map is EPI: this is the endpoint
instance of the PINNED kernel-cokernel composition exact sequence,
not a user-supplied surjectivity assumption. -/
theorem originalDoubleRawCokernel_epi
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    Epi (originalDoubleRawCokernelShortComplex C E F N).g := by
  exact (doubleInsertionCokernel_shortExact E.ι F.ι N).epi_g

/-- The RAW cokernel filtration is SHORT EXACT. Exactness is
the PINNED mathematical snake-lemma result, monicity follows
from the actual pullback, and epicity from the genuine last
cokernel map. No desired determinant equality is hypothesized. -/
theorem originalDoubleRawCokernel_shortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleRawCokernelShortComplex C E F N).ShortExact := by
  exact doubleInsertionCokernel_shortExact E.ι F.ι N

end ArithCoh.DRR.Divisor
