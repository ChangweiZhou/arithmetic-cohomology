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

#eval IO.eprintln "HORIZONTAL_ROW before originalCompatibleArithmeticH0Left"

noncomputable def originalCompatibleArithmeticH0Left : TwoTermH0 M.d ≃ₗ[𝓞 K]
    HR (baseHom C.f) (twistDown E.ι N) 0 :=
  M.H0_equiv.trans (commonCechTruncationH0 C (twistDown E.ι N))

#eval IO.eprintln "HORIZONTAL_ROW before originalCompatibleArithmeticH1Left"

noncomputable def originalCompatibleArithmeticH1Left : TwoTermH1 M.d ≃ₗ[𝓞 K]
    HR (baseHom C.f) (twistDown E.ι N) 1 :=
  M.H1_equiv.trans (commonCechTruncationH1 C (twistDown E.ι N) hA)

#eval IO.eprintln "HORIZONTAL_ROW before originalCompatibleArithmeticH0Middle"

noncomputable def originalCompatibleArithmeticH0Middle :
    letI := curveInsertionQuotientH0_projective C E N hN
    TwoTermH0 (ExtensionModel.differential T M) ≃ₗ[𝓞 K] HR (baseHom C.f) N 0 := by
  letI := curveInsertionQuotientH0_projective C E N hN
  exact (B).H0_equiv.trans (commonCechTruncationH0 C N)

#eval IO.eprintln "HORIZONTAL_ROW before originalCompatibleArithmeticH1Middle"

noncomputable def originalCompatibleArithmeticH1Middle :
    letI := curveInsertionQuotientH0_projective C E N hN
    TwoTermH1 (ExtensionModel.differential T M) ≃ₗ[𝓞 K] HR (baseHom C.f) N 1 := by
  letI := curveInsertionQuotientH0_projective C E N hN
  exact (B).H1_equiv.trans (commonCechTruncationH1 C N hN)

#eval IO.eprintln "HORIZONTAL_ROW before originalCompatibleArithmeticH0Quotient"

noncomputable def originalCompatibleArithmeticH0Quotient :
    TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N)) ≃ₗ[𝓞 K]
      HR (baseHom C.f) (restrictQuot E.ι N) 0 :=
  commonCechTruncationH0 C (restrictQuot E.ι N)

end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "HORIZONTAL_ROW MAPS module complete"
