module

public import RequestProject.DRR.Divisor.OriginalDoubleS6ImageFiltrations
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6Exact
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The ORIGINAL double-Cartier kernel -> N -> TOTAL quotient is exact in S6

The earlier two supported filtrations proved that
  Q_E(N(-F)) -> Q_total -> Q_F(N), and
  Q_F(N(-E)) -> Q_total -> Q_E(N)
give exact sequences of the ORIGINAL two-term S6 complexes.

For a FULL original 3x3 determinant diagram one also needs the
THIRD sequence with source the ACTUAL double Cartier kernel:
  0 -> N(-F)(-E) -> N -> Q_total -> 0.

The first morphism is already proved mono as the COMPOSITE of the
two original Cartier kernel inclusions, not by asserting a generic
exactness interface. The second is literally the categorical cokernel
projection defining Q_total. Thus the original sheaf-level
ShortExact follows from Mathlib's `ShortComplex.exact_cokernel`,
the ACTUAL original mono and the cokernel epi.

The initial double-kernel sheaf is an ACTUAL line bundle, so its
pushforward into the FIXED original projective embedding is
quasicoherent and has H2=0. The existing
`ProjectiveCech.smartExact` then constructs the genuine
`ExactTwoTerm` of UNCHANGED S6 cochains/cycles.

The two-term insertion/projection maps are identified with the
ORIGINAL `originalOrderedCechInjection` and
`originalDoubleQuotientCechProjection`, not replacements with
independent finite models.

Together with the F/E quotient source sequences, this gives the
actual third side of the 3x3 original S6 diagram, with degree-one
exactness retained. The next step is to compare its raw Čech
quotients to the original finite-projective determinant models,
then establish the actual graded/Koszul determinant exchange.

NO Lean compile, CI or axiom audit was performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.ClosedImmersion ArithCoh.Projective ArithCoh.PNCoh
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Original short complex with source the ACTUAL double kernel,
target the unchanged original N, and last the TRUE global
cokernel Q_{E,F}(N). -/
def originalDoubleKernelTotalSheafSequence
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    ShortComplex C.X.Modules :=
  ShortComplex.mk
    (originalOrderedSheafInjection C E F N)
    (originalDoubleSupportedQuotientProjection C E F N)
    (cokernel.condition (originalOrderedSheafInjection C E F N))

/-- The ORIGINAL double-kernel/cokernel sequence is genuinely
short exact: source inclusion mono from two original geometric
Cartier monos, middle exactness by the genuine categorical
cokernel universal property, and projection epi by cokernel. -/
theorem originalDoubleKernelTotalShortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleKernelTotalSheafSequence C E F N).ShortExact := by
  letI := originalOrderedSheafInjection_mono C E F N hN
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_cokernel (originalOrderedSheafInjection C E F N))
    inferInstance inferInstance

/-- Push this SAME original short exact source through the
original fixed projective embedding; no new ambient curve. -/
def originalDoubleKernelTotalAmbientSheafSequence
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    ShortComplex (space (𝓞 K) C.dimension).Modules :=
  (originalDoubleKernelTotalSheafSequence C E F N).map
    (Scheme.Modules.pushforward C.embedding)

/-- Original closed-immersion pushforward preserves the exactness
of the ACTUAL double-kernel/cokernel source. -/
theorem originalDoubleKernelTotalAmbientShortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleKernelTotalAmbientSheafSequence C E F N).ShortExact := by
  haveI := C.closed
  exact closedImmersion_pushforward_shortExact C.embedding _
    (originalDoubleKernelTotalShortExact C E F N hN)

/-- The ORIGINAL double kernel is a genuine locally-rank-one
module sheaf; its original ambient pushforward is quasicoherent. -/
theorem originalDoubleKernelTotalFirst_isQuasicoherent
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ((originalDoubleKernelTotalAmbientSheafSequence C E F N).X₁).IsQuasicoherent := by
  let hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  let hNEF := locallyRankOne_twistDown E.ι (twistDown F.ι N) E.cartier hNF
  change ((Scheme.Modules.pushforward C.embedding).obj
    (twistDown E.ι (twistDown F.ι N))).IsQuasicoherent
  exact arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C _
    (localFrames_of_locallyRankOne _ hNEF)

/-- The ORIGINAL double kernel has H2=0, by the true
arithmetic-curve amplitude theorem for that locally-rank-one
sheaf, and original closed-immersion cohomology transport. -/
theorem originalDoubleKernelTotalFirst_H2_subsingleton
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton (HR (pnBase (𝓞 K) C.dimension)
      (originalDoubleKernelTotalAmbientSheafSequence C E F N).X₁ 2) := by
  let hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  let hNEF := locallyRankOne_twistDown E.ι (twistDown F.ι N) E.cartier hNF
  haveI : Subsingleton
      (HR (baseHom C.f) (twistDown E.ι (twistDown F.ι N)) 2) :=
    arithmetic_HR_subsingleton C _ hNEF 2 (by decide)
  change Subsingleton
    (HR (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj
        (twistDown E.ι (twistDown F.ι N))) 2)
  exact (arithmeticCurve_sheafH_linearEquiv C _ 2).toEquiv.subsingleton

/-- A true ORIGINAL `ExactTwoTerm` for
N(-F)(-E) -> N -> Q_total. It is exact in BOTH Čech degrees
using original H2 vanishing, not simply on geometric H0. -/
def originalDoubleKernelTotalS6Exact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactTwoTerm
      (commonCechTruncation C
        (twistDown E.ι (twistDown F.ι N)))
      (commonCechTruncation C N)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)) := by
  let S := originalDoubleKernelTotalAmbientSheafSequence C E F N
  haveI : S.X₁.IsQuasicoherent :=
    originalDoubleKernelTotalFirst_isQuasicoherent C E F N hN
  haveI : Subsingleton (HR (pnBase (𝓞 K) C.dimension) S.X₁ 2) :=
    originalDoubleKernelTotalFirst_H2_subsingleton C E F N hN
  exact ProjectiveCech.smartExact S
    (originalDoubleKernelTotalAmbientShortExact C E F N hN)

/-- EXACT source side: the total original S6 injection is the
same `originalOrderedCechInjection` as used by all Round-19
double-kernel and Round-23 image-diamond theorems. -/
theorem originalDoubleKernelTotalS6Exact_injection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExtensionModel.ambientInjection
      (originalDoubleKernelTotalS6Exact C E F N hN) =
      originalOrderedCechInjection C E F N := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

/-- EXACT quotient side: same original global Q_total S6
projection used by the supported E/F and F/E filtration squares. -/
theorem originalDoubleKernelTotalS6Exact_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExtensionModel.ambientProjection
      (originalDoubleKernelTotalS6Exact C E F N hN) =
      originalDoubleQuotientCechProjection C E F N := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

end ArithCoh.DRR.Divisor
