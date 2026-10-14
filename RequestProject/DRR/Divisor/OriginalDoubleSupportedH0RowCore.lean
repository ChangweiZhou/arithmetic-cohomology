module

public import RequestProject.DRR.Divisor.OriginalSupportedAbelianSequenceCore
public import RequestProject.DRR.Divisor.SupportedQuotientH1
public import RequestProject.DRR.Divisor.SupportedCohomologyExactCore

/-! The original two-divisor supported H1 vanishing and actual integral H0 row. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.TwistGeneration ArithCoh.DRR.InsertionMaps
namespace ArithCoh.DRR.Divisor
variable {K : Type} [Field K] [NumberField K]

/-- The first original finite-flat supported sheaf has zero H1,
even though N(-F) may have NONZERO H1. -/
theorem originalInnerSupportedH1_subsingleton
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton (HR (baseHom C.f)
      (restrictQuot E.ι (twistDown F.ι N)) 1) :=
  restrictQuot_H1_subsingleton E.ι (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)

/-- The last original finite-flat supported sheaf likewise has zero H1. -/
theorem originalOuterSupportedH1_subsingleton
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton (HR (baseHom C.f) (restrictQuot F.ι N) 1) :=
  restrictQuot_H1_subsingleton F.ι N hN

/-- The original double-supported TOTAL quotient has zero H1, proved
from the actual original R-linear Ext LES of its actual short exact
sequence. No H1-acyclicity of N or either kernel is assumed. -/
theorem originalDoubleSupportedH1_subsingleton
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton (HR (baseHom C.f)
      (originalDoubleSupportedQuotient C E F N) 1) := by
  let S := originalDoubleSupportedAbelianShortComplex C E F N hN
  let ρA := baseAction (baseHom C.f)
    (restrictQuot E.ι (twistDown F.ι N))
  let ρQ := baseAction (baseHom C.f)
    (originalDoubleSupportedQuotient C E F N)
  let ρB := baseAction (baseHom C.f) (restrictQuot F.ι N)
  haveI : Subsingleton (RH ρA 1 ⊤) :=
    originalInnerSupportedH1_subsingleton C E F N hN
  haveI : Subsingleton (RH ρB 1 ⊤) :=
    originalOuterSupportedH1_subsingleton C E F N hN
  exact middleH1_subsingleton_of_supportedEnds
    (originalDoubleSupportedAbelianShortExact C E F N hN)
    ρA ρQ ρB
    (originalDoubleSupportedAbelian_first_baseComm C E F N hN)
    (originalDoubleSupportedAbelian_last_baseComm C E F N hN)
    ⊤

/-- The ACTUAL original cohomology H0 filtration, over O_K.
Its injection and quotient are precisely the original
`cohomologyLinearMap` of the two source sheaf maps; the
injectivity, surjectivity and exactness fields follow from
the original Ext long exact sequence and first-support H1=0. -/
def originalDoubleSupportedH0Row
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactRow (𝓞 K)
      (HR (baseHom C.f) (restrictQuot E.ι (twistDown F.ι N)) 0)
      (HR (baseHom C.f) (originalDoubleSupportedQuotient C E F N) 0)
      (HR (baseHom C.f) (restrictQuot F.ι N) 0) := by
  let ρA := baseAction (baseHom C.f)
    (restrictQuot E.ι (twistDown F.ι N))
  let ρQ := baseAction (baseHom C.f)
    (originalDoubleSupportedQuotient C E F N)
  let ρB := baseAction (baseHom C.f) (restrictQuot F.ι N)
  haveI : Subsingleton (RH ρA 1 ⊤) :=
    originalInnerSupportedH1_subsingleton C E F N hN
  exact supportedH0ExactRowOfAcyclicFirst
    (originalDoubleSupportedAbelianShortExact C E F N hN)
    ρA ρQ ρB
    (originalDoubleSupportedAbelian_first_baseComm C E F N hN)
    (originalDoubleSupportedAbelian_last_baseComm C E F N hN)
    ⊤

/-- The original H0-row injection is the ACTUAL map from the
finite-flat E-supported quotient sheaf, not a chosen linear embedding. -/
theorem originalDoubleSupportedH0Row_i
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedH0Row C E F N hN).i =
      cohomologyLinearMap (baseHom C.f)
        (originalInnerSupportToDoubleQuotient C E F N hN) 0 := rfl

/-- The original H0-row projection is the ACTUAL global
total-quotient-to-F restriction cohomology map. -/
theorem originalDoubleSupportedH0Row_q
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedH0Row C E F N hN).q =
      cohomologyLinearMap (baseHom C.f)
        (originalDoubleSupportedQuotientToLast C E F N) 0 := rfl


end ArithCoh.DRR.Divisor
