import SourceThetaDataCarrier
import ActualThetaKummerSourceTypes

/-!
# Constant-restriction data, WITHOUT either surjectivity field

`ArithmeticProjection` (in `ActualThetaKummerSourceTypes`) bundles a genuine constant-field
embedding `c`, an actual restriction `r : PiEtale →* GK`, constant pinning, continuity, the
exact restriction identity AND both surjectivity statements (étale and tempered).

The marked-path construction and the arithmetic section square only use the first three
pieces of data (`c`, pinning, continuity of `r`, and the restriction identity).  This file
isolates exactly those, as `ConstantRestrictionData`, so the path and the square can be
applied to the independently constructed pair (`ActualOriginalThetaConstantRestriction`)
BEFORE any surjectivity is known.  Every `ArithmeticProjection` forgets to such data
(`ArithmeticProjection.toConstantData`), with the same accessors definitionally.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualThetaKummerSourceTypes
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualLocalFieldRealization
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)

/-- Constant embedding, pinned to the native completion, and a continuous actual
restriction map satisfying the exact restriction identity.  No surjectivity. -/
def ConstantRestrictionData :=
  Σ c : PadicAlgCl (ActualNonarchPrimeStrip.prime D w) →+* FunctionClosure h27 D w,
    {r : PiEtale h27 D w →* GK h27 D w //
      PreservesNativeConstants h27 D w c ∧ Continuous r ∧ IsConstantRestriction h27 D w c r}

/-- The retained genuine constant-field embedding. -/
def ConstantRestrictionData.constants (A : ConstantRestrictionData h27 D w) := A.1
/-- The retained actual restriction map. -/
def ConstantRestrictionData.etaleProjection (A : ConstantRestrictionData h27 D w) := A.2.1
/-- The constant embedding extends the original native completion embedding. -/
theorem ConstantRestrictionData.constants_base (A : ConstantRestrictionData h27 D w) :
    PreservesNativeConstants h27 D w (A.constants h27 D w) := A.2.2.1
/-- The restriction map is continuous. -/
theorem ConstantRestrictionData.continuous_etale (A : ConstantRestrictionData h27 D w) :
    Continuous (A.etaleProjection h27 D w) := A.2.2.2.1
/-- Every actual function-field lift acts on constants by the retained restriction. -/
theorem ConstantRestrictionData.restriction (A : ConstantRestrictionData h27 D w) :
    IsConstantRestriction h27 D w (A.constants h27 D w) (A.etaleProjection h27 D w) :=
  A.2.2.2.2

/-- Forgetting both surjectivity fields of a full arithmetic projection. -/
def ArithmeticProjection.toConstantData (A : ArithmeticProjection h27 D w) :
    ConstantRestrictionData h27 D w :=
  ⟨A.constants h27 D w, A.etaleProjection h27 D w, A.constants_base h27 D w,
    A.continuous_etale h27 D w, A.restriction h27 D w⟩

theorem ArithmeticProjection.toConstantData_constants (A : ArithmeticProjection h27 D w) :
    (A.toConstantData h27 D w).constants h27 D w = A.constants h27 D w := rfl

theorem ArithmeticProjection.toConstantData_etaleProjection (A : ArithmeticProjection h27 D w) :
    (A.toConstantData h27 D w).etaleProjection h27 D w = A.etaleProjection h27 D w := rfl

end Iut.SourceFaithful.ActualThetaKummerSourceTypes
