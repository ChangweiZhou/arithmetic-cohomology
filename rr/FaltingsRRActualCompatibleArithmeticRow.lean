import FaltingsRRActualCompatibleArithmeticInclusion0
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

#eval IO.eprintln "HORIZONTAL_ROW before originalCompatibleArithmetic_projection"

/-- Second actual arrow: augmentation_projection, then actual restriction. -/
theorem originalCompatibleArithmetic_projection :
    letI := curveInsertionQuotientH0_projective C E N hN
    ∀ x : TwoTermH0 (ExtensionModel.differential T M),
    originalCompatibleArithmeticH0Quotient C E N
      (((ExtensionModel.finiteProjection T M).H0map x).val) =
    originalImageRestriction C E N (originalCompatibleArithmeticH0Middle C E N hN M x) := by
  letI := curveInsertionQuotientH0_projective C E N hN
  intro x
  have hrow := congrArg
    (fun u : TwoTermHom (ExtensionModel.differential T M)
      (commonCechTruncation C (restrictQuot E.ι N)) => u.H0map x)
    (ExtensionModel.augmentation_projection T M)
  dsimp only at hrow
  have hleft := LinearMap.congr_fun
    (TwoTermHom.H0map_comp
      (ExtensionModel.quotientToAmbient (dC := commonCechTruncation C (restrictQuot E.ι N)))
      (ExtensionModel.finiteProjection T M)) x
  have hright := LinearMap.congr_fun
    (TwoTermHom.H0map_comp (ExtensionModel.ambientProjection T)
      (ExtensionModel.toMiddle T M)) x
  have hrowApplied := hleft.symm.trans (hrow.trans hright)
  have hproj := congrArg
    (fun u : TwoTermHom (commonCechTruncation C N)
      (commonCechTruncation C (restrictQuot E.ι N)) =>
        u.H0map ((ExtensionModel.toMiddle T M).H0map x))
    (curveInsertionExact_projection C E N hN)
  have hcohom := congrArg (commonCechTruncationH0 C (restrictQuot E.ι N)) (hrowApplied.trans hproj)
  have hnatural := commonCechTruncationH0_naturality C (insertionSequence E.ι N).g
    ((ExtensionModel.toMiddle T M).H0map x)
  exact hcohom.trans hnatural

#eval IO.eprintln "HORIZONTAL_ROW before originalCompatibleArithmetic_connecting"

/-- Third actual arrow: finiteExtension_connecting followed by the literal
smart Snake-to-Ext calculation. The extension block is not killed. -/
theorem originalCompatibleArithmetic_connecting
    (x : TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :
    letI := curveInsertionQuotientH0_projective C E N hN
    originalCompatibleArithmeticH1Left C E N hN M
      (Submodule.Quotient.mk (ExtensionModel.finiteExtension T M x)) =
    originalImageConnecting C E N hN (originalCompatibleArithmeticH0Quotient C E N x) := by
  letI := curveInsertionQuotientH0_projective C E N hN
  change commonCechTruncationH1 C (twistDown E.ι N) hA
    (M.H1_equiv (Submodule.Quotient.mk (ExtensionModel.finiteExtension T M x))) = _
  rw [ExtensionModel.finiteExtension_connecting]
  exact originalCurveInsertion_smartConnecting C E N hN x

#eval IO.eprintln "HORIZONTAL_ROW before originalCompatibleArithmetic_inclusion1"

/-- Fourth actual arrow, retaining BOTH full H1 groups. -/
theorem originalCompatibleArithmetic_inclusion1 (x : TwoTermH1 M.d) :
    letI := curveInsertionQuotientH0_projective C E N hN
    originalCompatibleArithmeticH1Middle C E N hN M
      ((ExtensionModel.finiteInjection T M).H1map x) =
    originalImageInclusion C E N 1 (originalCompatibleArithmeticH1Left C E N hN M x) := by
  letI := curveInsertionQuotientH0_projective C E N hN
  have hrow := congrArg
    (fun u : TwoTermHom M.d (commonCechTruncation C N) => u.H1map x)
    (ExtensionModel.augmentation_injection T M)
  dsimp only at hrow
  have hleft := LinearMap.congr_fun
    (TwoTermHom.H1map_comp (ExtensionModel.toMiddle T M)
      (ExtensionModel.finiteInjection T M)) x
  have hright := LinearMap.congr_fun
    (TwoTermHom.H1map_comp (ExtensionModel.ambientInjection T) M.toC) x
  have hrowApplied := hleft.symm.trans (hrow.trans hright)
  have hinc := congrArg
    (fun u : TwoTermHom (commonCechTruncation C (twistDown E.ι N))
      (commonCechTruncation C N) => u.H1map (M.H1_equiv x))
    (curveInsertionExact_injection C E N hN)
  have hcohom := congrArg (commonCechTruncationH1 C N hN) (hrowApplied.trans hinc)
  have hnatural := commonCechTruncationH1_naturality C (insertionSequence E.ι N).f hA hN (M.H1_equiv x)
  exact hcohom.trans hnatural

end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "HORIZONTAL_ROW module complete FaltingsRRActualCompatibleArithmeticRow"
