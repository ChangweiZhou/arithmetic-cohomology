module

public import RequestProject.DRR.Divisor.OriginalTwoStageFiniteComparison
public import RequestProject.DRR.Divisor.OriginalDoubleKernelExchange
public import RequestProject.BaseLinear.ProjectiveModel

/-!
# Lift the ACTUAL E/F double-kernel sheaf swap to the two finite source models

The E-then-F and F-then-E finite towers use genuine, independently
chosen finite projective S6 models of their original double kernels:
  M_EF models N(-F)(-E),
  M_FE models N(-E)(-F).

They CANNOT be identified by definition: the original two sheaves
differ as objects. The previous geometric work constructed the
actual line-sheaf isomorphism
  doubleTwistDownCommutes : N(-F)(-E) ≅ N(-E)(-F)
which the EXISTING functor
  commonCechTruncationMap
sends to a genuine integral two-term S6 quasi-isomorphism,
with its entire original degree-one cokernel.

This module lifts THAT ACTUAL order-swap chain map from the
E/F source finite model M_EF to the F/E source finite model
M_FE via the already proved S4 projective lifting theorem
`exists_lift_of_quasiIso`. The lift includes a genuine
integral two-term chain HOMOTOPY over the original S6 source.
It is a quasi-isomorphism on all original H0/H1, not an
equality of rank or a chosen determinant scalar.

This is the right source comparison for subsequent
finite-projective 3x3 two-order compatibility, rather than
postulating that the two original double-kernel models coincide.
The compatibility with both ambient finite insertion towers
and their graded quotient Koszul permutation is still open.

UNCOMPILED Lean source; no axiom audit or CI.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL source double-kernel S6 order swap, coming
from the ORIGINAL geometric Cartier sheaf isomorphism. -/
def originalTwoOrderKernelS6Map
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (commonCechTruncation C
        (twistDown E.ι (twistDown F.ι N)))
      (commonCechTruncation C
        (twistDown F.ι (twistDown E.ι N))) :=
  commonCechTruncationMap C
    (doubleTwistDownCommutes C E F N hN).hom

/-- The original source order swap is an ACTUAL two-term
quasi-isomorphism including its integral degree-one cohomology. -/
theorem originalTwoOrderKernelS6Map_isQuasiIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsQuasiIso (originalTwoOrderKernelS6Map C E F N hN) :=
  commonCechTruncationMap_isQuasiIso C
    (doubleTwistDownCommutes C E F N hN)

/-- An ACTUAL projective lifting problem over the original
S6 order-swap source: source finite model M_EF, target finite
model M_FE and the genuine geometric chain map. -/
private theorem originalTwoOrderKernelLift_exists
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ∃ f : TwoTermHom
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTwoStageKernelFiniteModel C F E N hN).d,
      Nonempty (TwoTermHomotopy
        ((originalTwoStageKernelFiniteModel C F E N hN).toC.comp f)
        ((originalTwoOrderKernelS6Map C E F N hN).comp
          (originalTwoStageKernelFiniteModel C E F N hN).toC)) :=
  exists_lift_of_quasiIso
    ((originalTwoOrderKernelS6Map C E F N hN).comp
      (originalTwoStageKernelFiniteModel C E F N hN).toC)
    (originalTwoStageKernelFiniteModel C F E N hN).toC
    (originalTwoStageKernelFiniteModel C F E N hN).quasiIso

/-- A genuine O_K-linear finite source-model map lifting
the ACTUAL original Cartier double-kernel order swap. -/
def originalTwoOrderKernelFiniteComparison
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageKernelFiniteModel C E F N hN).d
      (originalTwoStageKernelFiniteModel C F E N hN).d :=
  Classical.choose (originalTwoOrderKernelLift_exists C E F N hN)

/-- The lift is accompanied by an ACTUAL integral two-term homotopy
over the original sheaf-induced S6 source isomorphism. -/
def originalTwoOrderKernelFiniteComparison_homotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHomotopy
      ((originalTwoStageKernelFiniteModel C F E N hN).toC.comp
        (originalTwoOrderKernelFiniteComparison C E F N hN))
      ((originalTwoOrderKernelS6Map C E F N hN).comp
        (originalTwoStageKernelFiniteModel C E F N hN).toC) :=
  (Classical.choose_spec (originalTwoOrderKernelLift_exists
    C E F N hN)).some

/-- The source finite comparison is a full integral
quasi-isomorphism, proved by the actual S6 order-swap
quasi-isomorphism and its original projective lifting homotopy.
It does not require either source H1 to vanish. -/
theorem originalTwoOrderKernelFiniteComparison_isQuasiIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsQuasiIso
      (originalTwoOrderKernelFiniteComparison C E F N hN) := by
  have hSrc : IsQuasiIso
      ((originalTwoOrderKernelS6Map C E F N hN).comp
        (originalTwoStageKernelFiniteModel C E F N hN).toC) :=
    (originalTwoOrderKernelS6Map_isQuasiIso C E F N hN).comp
      (originalTwoStageKernelFiniteModel C E F N hN).quasiIso
  exact isQuasiIso_of_comp_homotopy hSrc
    (originalTwoStageKernelFiniteModel C F E N hN).quasiIso
    (originalTwoOrderKernelFiniteComparison C E F N hN)
    (originalTwoOrderKernelFiniteComparison_homotopy C E F N hN)

end ArithCoh.DRR.Divisor
