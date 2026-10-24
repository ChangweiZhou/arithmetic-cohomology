import FaltingsRRActualCompatibleArithmeticRowMaps
import FaltingsRRActualSmartTruncationConnecting
import FaltingsOriginalImageGenericRows
import RequestProject.DRR.Divisor.CurveInsertionMaps

/-! CHECKED COMPONENT SOURCE. All four actual finite-to-arithmetic arrows.
No commuting square is a premise. The quotient is the original smart cycles;
the first and last groups retain the full original cohomology. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C (twistDown E.ι N)))
local instance : AddCommGroup
    (TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :=
  Submodule.addCommGroup _
local instance : Module (𝓞 K)
    (TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :=
  Submodule.module _
local instance (L : C.X.Modules) : AddCommGroup (TwoTermH1 (commonCechTruncation C L)) :=
  Submodule.Quotient.addCommGroup _
local instance (L : C.X.Modules) : Module (𝓞 K) (TwoTermH1 (commonCechTruncation C L)) :=
  Submodule.Quotient.module _
local notation "T" => curveInsertionExact C E N hN
local notation "B" => curveInsertionMiddleModel C E N hN M
local notation "hA" => locallyRankOne_twistDown E.ι N E.cartier hN

#eval IO.eprintln "HORIZONTAL_ROW before originalCompatibleArithmetic_inclusion0"

/-- First actual arrow: augmentation_injection, then actual H0 naturality. -/
theorem originalCompatibleArithmetic_inclusion0 (x : TwoTermH0 M.d) :
    letI := curveInsertionQuotientH0_projective C E N hN
    originalCompatibleArithmeticH0Middle C E N hN M
      ((ExtensionModel.finiteInjection T M).H0map x) =
    originalImageInclusion C E N 0 (originalCompatibleArithmeticH0Left C E N M x) := by
  letI := curveInsertionQuotientH0_projective C E N hN
  have hrow := congrArg
    (fun u : TwoTermHom M.d (commonCechTruncation C N) => u.H0map x)
    (ExtensionModel.augmentation_injection T M)
  dsimp only at hrow
  rw [TwoTermHom.H0map_comp, TwoTermHom.H0map_comp, LinearMap.comp_apply] at hrow
  have hinc := congrArg
    (fun u : TwoTermHom (commonCechTruncation C (twistDown E.ι N))
      (commonCechTruncation C N) => u.H0map (M.H0_equiv x))
    (curveInsertionExact_injection C E N hN)
  have hcohom := congrArg (commonCechTruncationH0 C N) (hrow.trans hinc)
  have hnatural := commonCechTruncationH0_naturality C (insertionSequence E.ι N).f (M.H0_equiv x)
  exact hcohom.trans hnatural

end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "HORIZONTAL_ROW ORIGINAL INCLUSION0 DECLARATION RETURNED"
