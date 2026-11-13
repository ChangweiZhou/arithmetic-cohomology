import FaltingsRRActualArithmeticPointHelpers06
import FaltingsRRActualCompatiblePointMaps
import FaltingsRRActualCompatibleScalarExtension
import FaltingsImageDensityFrames
import FaltingsRRActualArithmeticQuotientPoint
import FaltingsRROriginalRetainedTransportCore

/-! Accepted original full-map insertion naturality (2026-10-25).
Extracts existing original map naturality without fixed-generator evaluation
or final quotient-basis conversion. Original four-arrow proofs and hNatural
are unchanged. See README for qualified retained-writer provenance, fatal
importing audit, and source-only publication normalization. -/

-- The historical receipt checked this module at the default instance budget; a larger
-- budget makes failing instance searches in the proof run for hours.
set_option synthInstance.maxHeartbeats 20000
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open scoped Classical TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.FiniteHermitian ArithCoh.DRR.Divisor
open ArithCoh.DRR.ComplexComparison ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
local macro "insertionPointCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local elab "compatiblePoint%" n:ident : term => do
  let env ← Lean.getEnv
  let name := `ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange name
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else name)) none
local macro "compatibleInclusion%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "compatibleProjection%" : term =>
  return Lean.mkIdent
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjectionSquare
local macro "compatibleConnecting%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalKappaLambdaAssembly
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalConnectingSquare)
local macro "compatibleTransportTrans%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalRetainedTransportCore
    `ArithCoh.Faltings.RiemannRochConstruction.retainedCohomologyTransport_trans)
namespace ArithCoh.Faltings.RiemannRochConstruction
open OriginalCompatibleExtension
open scoped ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleProductL2
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "A₀" => twistDown E.ι N
local notation "hA" => locallyRankOne_twistDown E.ι N E.cartier hN
local notation "M" => commonCechFiniteModel C.toProjectiveFlatRelativeCurve A₀ hA
local notation "T" => curveInsertionExact C.toProjectiveFlatRelativeCurve E N hN
local notation "B" => curveInsertionMiddleModel C.toProjectiveFlatRelativeCurve E N hN M
local notation "Q₀" => TwoTermH0 (commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N))
local instance : AddCommGroup Q₀ := Submodule.addCommGroup _
local instance : Module (𝓞 K) Q₀ := Submodule.module _
local instance (F : C.X.Modules) : AddCommGroup
    (TwoTermH1 (commonCechTruncation C.toProjectiveFlatRelativeCurve F)) :=
  Submodule.Quotient.addCommGroup _
local instance (F : C.X.Modules) : Module (𝓞 K)
    (TwoTermH1 (commonCechTruncation C.toProjectiveFlatRelativeCurve F)) :=
  Submodule.Quotient.module _
local notation "p₀" => integralDeterminantData (𝓞 K) K (M).P0
local notation "p₁" => integralDeterminantData (𝓞 K) K (M).P1
local notation "b₀" => integralDeterminantData (𝓞 K) K ((M).P0 × Q₀)
local notation "c₀" => curveInsertionQuotientData C.toProjectiveFlatRelativeCurve E N hN
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) (M).P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) (M).P1
local notation "VQ" => complexTerm (R := 𝓞 K) (K := K) Q₀
local notation "VB" => complexTerm (R := 𝓞 K) (K := K) ((M).P0 × Q₀)
local notation "d" => complexDifferential (K := K) (M).d
local notation "e" => complexDifferential (K := K) (ExtensionModel.finiteExtension T M)
local notation "φ" => baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
local notation "ι" => arithmeticComplexSupportInclusion C.toProjectiveFlatRelativeCurve σ E
local notation "L" => complexLine C.toProjectiveFlatRelativeCurve σ N
local notation "hL" => complexLine_locallyRankOne C.toProjectiveFlatRelativeCurve σ N hN
local notation "S" => insertionSequence ι L
local notation "hS" => ArithCoh.TwistGeneration.kernelSequence_shortExact ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L)
local notation "a₀" => originalCompatiblePointH0Left C E N hN M σ
local notation "a₁" => originalCompatiblePointH1Left C E N hN M σ
local notation "z₀" => originalCompatiblePointH0Middle C E N hN M σ
local notation "z₁" => originalCompatiblePointH1Middle C E N hN M σ
local notation "q₀" => originalArithmeticQuotientPointH0 C E N hN σ
local notation "κ" => arithmeticOriginalKernelSheafMap C.toProjectiveFlatRelativeCurve σ E N
local notation "B₀" => B
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰

/-- Original full-map naturality, extracted before the generator detour. -/
theorem originalCompatiblePointInsertion_naturality_direct
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Module.Projective (𝓞 K) Q₀ := curveInsertionQuotientH0_projective C.toProjectiveFlatRelativeCurve E N hN
    letI : Module.Finite (𝓞 K) Q₀ := curveInsertionQuotientH0_finite C.toProjectiveFlatRelativeCurve E N hN
    letI : Subsingleton (TwoTermH1 (commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N))) :=
      curveInsertionQuotientH1_subsingleton C.toProjectiveFlatRelativeCurve E N hN
    letI : InnerProductSpace.Core ℂ V₀ :=
      (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ :=
      (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis p₁)
    letI : InnerProductSpace.Core ℂ VQ :=
      (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis c₀)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : NormedAddCommGroup VQ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := VQ)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ VQ := InnerProductSpace.ofCore _
    letI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L) :=
      closedImmersion_unit_epi ι L hL
    letI : FiniteDimensional ℂ (HR φ (S).X₁ 0) := Module.Finite.equiv a₀
    letI : FiniteDimensional ℂ (HR φ (S).X₁ 1) := Module.Finite.equiv a₁
    letI : FiniteDimensional ℂ (HR φ (S).X₂ 0) := Module.Finite.equiv z₀
    letI : FiniteDimensional ℂ (HR φ (S).X₂ 1) := Module.Finite.equiv z₁
    letI : FiniteDimensional ℂ (HR φ (S).X₃ 0) := Module.Finite.equiv q₀
    letI : Subsingleton (HR φ (S).X₃ 1) :=
      arithmeticComplexQuotientH1_subsingleton C.toProjectiveFlatRelativeCurve σ E N hN
    (insertion d e).trans (cohomologyExteriorTransport z₀ z₁) =
      (TensorProduct.congr (cohomologyExteriorTransport a₀ a₁)
        (topExteriorTransport q₀)).trans (sequenceImageInsertion φ S hS) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 BODY ENTRY"
    err.flush
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Projective (𝓞 K) Q₀ := curveInsertionQuotientH0_projective C.toProjectiveFlatRelativeCurve E N hN
  letI : Module.Finite (𝓞 K) Q₀ := curveInsertionQuotientH0_finite C.toProjectiveFlatRelativeCurve E N hN
  letI : Subsingleton (TwoTermH1 (commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N))) :=
    curveInsertionQuotientH1_subsingleton C.toProjectiveFlatRelativeCurve E N hN
  letI : InnerProductSpace.Core ℂ V₀ :=
    (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ :=
    (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis p₁)
  letI : InnerProductSpace.Core ℂ VQ :=
    (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis c₀)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : NormedAddCommGroup VQ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := VQ)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ VQ := InnerProductSpace.ofCore _
  letI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L) :=
    closedImmersion_unit_epi ι L hL
  letI : FiniteDimensional ℂ (HR φ (S).X₁ 0) := Module.Finite.equiv a₀
  letI : FiniteDimensional ℂ (HR φ (S).X₁ 1) := Module.Finite.equiv a₁
  letI : FiniteDimensional ℂ (HR φ (S).X₂ 0) := Module.Finite.equiv z₀
  letI : FiniteDimensional ℂ (HR φ (S).X₂ 1) := Module.Finite.equiv z₁
  letI : FiniteDimensional ℂ (HR φ (S).X₃ 0) := Module.Finite.equiv q₀
  letI : Subsingleton (HR φ (S).X₃ 1) :=
    arithmeticComplexQuotientH1_subsingleton C.toProjectiveFlatRelativeCurve σ E N hN
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 ORIGINAL INSTANCE BINDINGS RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 INTEGRAL FIRST SQUARE BEGIN"
    err.flush
  have hFirstIntegral :
      (originalCompatibleArithmeticH0Middle C.toProjectiveFlatRelativeCurve E N hN M).toLinearMap.comp ((ExtensionModel.finiteInjection T M).H0map) =
        (originalImageInclusion C.toProjectiveFlatRelativeCurve E N 0).comp (originalCompatibleArithmeticH0Left C.toProjectiveFlatRelativeCurve E N M).toLinearMap := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 INTEGRAL FIRST BODY ENTRY"
      err.flush
    apply LinearMap.ext
    intro x
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 INTEGRAL FIRST ORIGINAL ARITHMETIC LAW BEGIN"
      err.flush
    exact originalCompatibleArithmetic_inclusion0 C.toProjectiveFlatRelativeCurve E N hN M x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 INTEGRAL FIRST SQUARE RETURNED; BASECHANGE BEGIN"
    err.flush
  have compatibleIntegralFirst_baseChange (x) :
      (originalCompatibleArithmeticH0Middle C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _
        (((ExtensionModel.finiteInjection T M).H0map).baseChange ℂ x) =
      (originalImageInclusion C.toProjectiveFlatRelativeCurve E N 0).baseChange ℂ
        ((originalCompatibleArithmeticH0Left C.toProjectiveFlatRelativeCurve E N M).baseChange (𝓞 K) ℂ _ _ x) := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 BASECHANGE FIRST BODY ENTRY"
      err.flush
    have hb := congrArg (fun F => F.baseChange ℂ) hFirstIntegral
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 BASECHANGE FIRST CONGRARG RETURNED; ORIGINAL COERCION PASTE BEGIN"
      err.flush
    simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply,
      ← LinearEquiv.coe_baseChange] using LinearMap.congr_fun hb x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 BASECHANGE FIRST RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 INTEGRAL LAST SQUARE BEGIN"
    err.flush
  have hLastIntegral :
      (originalCompatibleArithmeticH1Middle C.toProjectiveFlatRelativeCurve E N hN M).toLinearMap.comp ((ExtensionModel.finiteInjection T M).H1map) =
        (originalImageInclusion C.toProjectiveFlatRelativeCurve E N 1).comp (originalCompatibleArithmeticH1Left C.toProjectiveFlatRelativeCurve E N hN M).toLinearMap := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 INTEGRAL LAST BODY ENTRY"
      err.flush
    apply LinearMap.ext
    intro x
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 INTEGRAL LAST ORIGINAL ARITHMETIC LAW BEGIN"
      err.flush
    exact originalCompatibleArithmetic_inclusion1 C.toProjectiveFlatRelativeCurve E N hN M x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 INTEGRAL LAST SQUARE RETURNED; BASECHANGE BEGIN"
    err.flush
  have compatibleIntegralLast_baseChange (x) :
      (originalCompatibleArithmeticH1Middle C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _
        (((ExtensionModel.finiteInjection T M).H1map).baseChange ℂ x) =
      (originalImageInclusion C.toProjectiveFlatRelativeCurve E N 1).baseChange ℂ
        ((originalCompatibleArithmeticH1Left C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _ x) := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 BASECHANGE LAST BODY ENTRY"
      err.flush
    have hb := congrArg (fun F => F.baseChange ℂ) hLastIntegral
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 BASECHANGE LAST CONGRARG RETURNED; ORIGINAL COERCION PASTE BEGIN"
      err.flush
    simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply,
      ← LinearEquiv.coe_baseChange] using LinearMap.congr_fun hb x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 BASECHANGE LAST RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 INTEGRAL PROJECTION SQUARE BEGIN"
    err.flush
  have hProjectionIntegral :
      (originalCompatibleArithmeticH0Quotient C.toProjectiveFlatRelativeCurve E N).toLinearMap.comp (((ExtensionModel.finiteRow0 (dC := commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N)) M).q).comp (LinearMap.ker (ExtensionModel.differential T M)).subtype) =
        (originalImageRestriction C.toProjectiveFlatRelativeCurve E N).comp (originalCompatibleArithmeticH0Middle C.toProjectiveFlatRelativeCurve E N hN M).toLinearMap := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 INTEGRAL PROJECTION BODY ENTRY"
      err.flush
    apply LinearMap.ext
    intro x
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 INTEGRAL PROJECTION ORIGINAL ARITHMETIC LAW BEGIN"
      err.flush
    exact originalCompatibleArithmetic_projection C.toProjectiveFlatRelativeCurve E N hN M x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 INTEGRAL PROJECTION SQUARE RETURNED; BASECHANGE BEGIN"
    err.flush
  have compatibleIntegralProjection_baseChange (x) :
      (originalCompatibleArithmeticH0Quotient C.toProjectiveFlatRelativeCurve E N).baseChange (𝓞 K) ℂ _ _
        ((((ExtensionModel.finiteRow0 (dC := commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N)) M).q).comp (LinearMap.ker (ExtensionModel.differential T M)).subtype).baseChange ℂ x) =
      (originalImageRestriction C.toProjectiveFlatRelativeCurve E N).baseChange ℂ
        ((originalCompatibleArithmeticH0Middle C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _ x) := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 BASECHANGE PROJECTION BODY ENTRY"
      err.flush
    have hb := congrArg (fun F => F.baseChange ℂ) hProjectionIntegral
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 BASECHANGE PROJECTION CONGRARG RETURNED; ORIGINAL COERCION PASTE BEGIN"
      err.flush
    simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply,
      ← LinearEquiv.coe_baseChange] using LinearMap.congr_fun hb x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 BASECHANGE PROJECTION RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 INTEGRAL CONNECTING SQUARE BEGIN"
    err.flush
  have hConnectingIntegral :
      (originalCompatibleArithmeticH1Left C.toProjectiveFlatRelativeCurve E N hN M).toLinearMap.comp ((LinearMap.range (M).d).mkQ.comp (ExtensionModel.finiteExtension T M)) =
        (originalImageConnecting C.toProjectiveFlatRelativeCurve E N hN).comp (originalCompatibleArithmeticH0Quotient C.toProjectiveFlatRelativeCurve E N).toLinearMap := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 INTEGRAL CONNECTING BODY ENTRY"
      err.flush
    apply LinearMap.ext
    intro x
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 INTEGRAL CONNECTING ORIGINAL ARITHMETIC LAW BEGIN"
      err.flush
    exact originalCompatibleArithmetic_connecting C.toProjectiveFlatRelativeCurve E N hN M x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 INTEGRAL CONNECTING SQUARE RETURNED; BASECHANGE BEGIN"
    err.flush
  have compatibleIntegralConnecting_baseChange (x) :
      (originalCompatibleArithmeticH1Left C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _
        (((LinearMap.range (M).d).mkQ.comp (ExtensionModel.finiteExtension T M)).baseChange ℂ x) =
      (originalImageConnecting C.toProjectiveFlatRelativeCurve E N hN).baseChange ℂ
        ((originalCompatibleArithmeticH0Quotient C.toProjectiveFlatRelativeCurve E N).baseChange (𝓞 K) ℂ _ _ x) := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 BASECHANGE CONNECTING BODY ENTRY"
      err.flush
    have hb := congrArg (fun F => F.baseChange ℂ) hConnectingIntegral
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 BASECHANGE CONNECTING CONGRARG RETURNED; ORIGINAL COERCION PASTE BEGIN"
      err.flush
    simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply,
      ← LinearEquiv.coe_baseChange] using LinearMap.congr_fun hb x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 BASECHANGE CONNECTING RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 SF BASIS SQUARE BEGIN"
    err.flush
  have sf : (z₀).toLinearMap.comp (f d e) = (PointPair.seqF φ S 0).comp (a₀).toLinearMap := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SF BODY ENTRY; FINBASIS EXT BEGIN"
      err.flush
    apply (Module.finBasis ℂ (H0 d)).ext
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SF FINBASIS EXT RETURNED"
      err.flush
    intro i
    let x := Module.finBasis ℂ (H0 d) i
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SF BASIS VECTOR BOUND; HP BEGIN"
      err.flush
    have hp : originalCompatibleProductH0 T M (f d e x) =
        (originalComplexConeHom (K := K) (ExtensionModel.finiteInjection T M)).H0map x := by
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "GENERATOR125 SF HP BODY ENTRY; SUBTYPE EXT BEGIN"
        err.flush
      apply Subtype.ext
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "GENERATOR125 SF SUBTYPE EXT RETURNED; ORIGINAL PRODUCT INL BEGIN"
        err.flush
      exact originalCompatibleProduct_inl T M x.val
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SF HP RETURNED; ORIGINAL FINITE POINT CHANGE BEGIN"
      err.flush
    change originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve N hN B₀ σ _ = _
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SF FINITE POINT CHANGE RETURNED; HP REWRITE BEGIN"
      err.flush
    refine (congrArg
      (originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve N hN B₀ σ) hp).trans ?_
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SF HP REWRITE RETURNED; ORIGINAL ARITHMETIC POINT CHANGE BEGIN"
      err.flush
    change (compatiblePoint% arithmeticPointH0) C.toProjectiveFlatRelativeCurve σ N hN
        ((originalCompatibleArithmeticH0Middle C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _
          (originalDoubleFiniteH0 (K := K) (ExtensionModel.differential T M)
            ((originalComplexConeHom (K := K) (ExtensionModel.finiteInjection T M)).H0map x))) = _
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SF ARITHMETIC POINT CHANGE RETURNED; DOUBLE FINITE NATURALITY AND BASECHANGE REWRITE BEGIN"
      err.flush
    have hDouble := originalDoubleFiniteH0_naturality
      (R := 𝓞 K) (K := K)
      (P0 := (M).P0) (P1 := (M).P1)
      (Q0 := (M).P0 × Q₀) (Q1 := (M).P1)
      («d» := (M).d) (d' := ExtensionModel.differential T M)
      (ExtensionModel.finiteInjection T M) x
    have hDoubleLift := congrArg
      ((originalCompatibleArithmeticH0Middle C.toProjectiveFlatRelativeCurve E N hN M).baseChange
        (𝓞 K) ℂ _ _) hDouble
    have hIntegral := compatibleIntegralFirst_baseChange
      (originalDoubleFiniteH0 (R := 𝓞 K) (K := K) (M).d x)
    refine (congrArg
      ((compatiblePoint% arithmeticPointH0) C.toProjectiveFlatRelativeCurve σ N hN)
      (hDoubleLift.trans hIntegral)).trans ?_
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SF NATURALITY REWRITE RETURNED; ORIGINAL ARITHMETIC INCLUSION APPLICATION BEGIN"
      err.flush
    exact LinearMap.congr_fun ((compatibleInclusion% actualArithmeticPointH0_inclusion) C.toProjectiveFlatRelativeCurve σ E N hN)
      ((originalCompatibleArithmeticH0Left C.toProjectiveFlatRelativeCurve E N M).baseChange (𝓞 K) ℂ _ _
        (originalDoubleFiniteH0 (K := K) (M).d x))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 SF BASIS SQUARE RETURNED; SQ BASIS SQUARE BEGIN"
    err.flush
  have sq : (q₀).toLinearMap.comp (q d e) = (PointPair.seqG φ S 0).comp (z₀).toLinearMap := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ BODY ENTRY; FINBASIS EXT BEGIN"
      err.flush
    apply (Module.finBasis ℂ (H0 (middleDifferential d e))).ext
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ FINBASIS EXT RETURNED"
      err.flush
    intro i
    let x := Module.finBasis ℂ (H0 (middleDifferential d e)) i
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ BASIS VECTOR BOUND; ORIGINAL PRODUCT H0 BINDING BEGIN"
      err.flush
    let y := originalCompatibleProductH0 T M x
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ PRODUCT H0 BOUND; ORIGINAL FINITE ROW BINDING BEGIN"
      err.flush
    let r := (ExtensionModel.finiteRow0 (dC := commonCechTruncation C.toProjectiveFlatRelativeCurve (restrictQuot E.ι N)) M).q
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ FINITE ROW BOUND; HP BEGIN"
      err.flush
    have hp : q d e x = complexDifferential (K := K) r y.val := by
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "GENERATOR125 SQ HP BODY ENTRY; ORIGINAL PRODUCT SND BEGIN"
        err.flush
      have hh := originalCompatibleProduct_snd T M y.val
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "GENERATOR125 SQ PRODUCT SND RETURNED; HP SIMPA BEGIN"
        err.flush
      simpa only [y,originalCompatibleProductH0_val,LinearEquiv.apply_symm_apply,q,LinearMap.comp_apply,
        LinearMap.snd_apply] using hh
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ HP RETURNED; ORIGINAL QUOTIENT POINT CHANGE BEGIN"
      err.flush
    change arithmeticOriginalQuotientH0 C.toProjectiveFlatRelativeCurve σ E N hN
      ((originalCompatibleArithmeticH0Quotient C.toProjectiveFlatRelativeCurve E N).baseChange (𝓞 K) ℂ _ _
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ (q d e x))) = _
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ QUOTIENT POINT CHANGE RETURNED; ORIGINAL DOUBLE READBACK REWRITE BEGIN"
      err.flush
    have hCancel := originalDoubleCancel_natural
      (R := 𝓞 K) (K := K) (P := (M).P0 × Q₀) (Q := Q₀) r y.val
    have hSubtype := originalDoubleFiniteH0_subtype
      (R := 𝓞 K) (K := K) (P := (M).P0 × Q₀) (Q := (M).P1)
      (ExtensionModel.differential T M) y
    have hProjectionInput :=
      (congrArg
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀) hp).trans
        (hCancel.trans (congrArg (r.baseChange ℂ) hSubtype))
    refine (congrArg
      (arithmeticOriginalQuotientH0 C.toProjectiveFlatRelativeCurve σ E N hN)
      (congrArg
        ((originalCompatibleArithmeticH0Quotient C.toProjectiveFlatRelativeCurve E N).baseChange
          (𝓞 K) ℂ _ _) hProjectionInput)).trans ?_
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ READBACK REWRITE RETURNED; BASECHANGE COMPOSITE IDENTITY BEGIN"
      err.flush
    have hcomp : r.baseChange ℂ
        (((LinearMap.ker (ExtensionModel.differential T M)).subtype).baseChange ℂ
          (originalDoubleFiniteH0 (K := K) (ExtensionModel.differential T M) y)) =
        (r.comp (LinearMap.ker (ExtensionModel.differential T M)).subtype).baseChange ℂ
          (originalDoubleFiniteH0 (K := K) (ExtensionModel.differential T M) y) := by
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "GENERATOR125 SQ COMPOSITE BODY ENTRY; BASECHANGE COMP REWRITE BEGIN"
        err.flush
      have hcompValue := LinearMap.congr_fun
        (LinearMap.baseChange_comp (R := 𝓞 K) (A := ℂ)
          (f := (LinearMap.ker (ExtensionModel.differential T M)).subtype) (g := r))
        (originalDoubleFiniteH0 (R := 𝓞 K) (K := K) (ExtensionModel.differential T M) y)
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "GENERATOR125 SQ BASECHANGE COMP REWRITE RETURNED; RFL BEGIN"
        err.flush
      exact hcompValue.symm
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ COMPOSITE IDENTITY RETURNED; INTEGRAL PROJECTION REWRITE BEGIN"
      err.flush
    have hProjectionLift := congrArg
      ((originalCompatibleArithmeticH0Quotient C.toProjectiveFlatRelativeCurve E N).baseChange
        (𝓞 K) ℂ _ _) hcomp
    have hIntegral := compatibleIntegralProjection_baseChange
      (originalDoubleFiniteH0 (R := 𝓞 K) (K := K) (ExtensionModel.differential T M) y)
    refine (congrArg
      (arithmeticOriginalQuotientH0 C.toProjectiveFlatRelativeCurve σ E N hN)
      (hProjectionLift.trans hIntegral)).trans ?_
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SQ INTEGRAL REWRITE RETURNED; ORIGINAL PROJECTION SQUARE APPLICATION BEGIN"
      err.flush
    exact LinearMap.congr_fun (compatibleProjection% C.toProjectiveFlatRelativeCurve σ E N hN).symm
      ((originalCompatibleArithmeticH0Middle C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _
        (originalDoubleFiniteH0 (K := K) (ExtensionModel.differential T M) y))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 SQ BASIS SQUARE RETURNED; SDELTA BASIS SQUARE BEGIN"
    err.flush
  have sδ : (a₁).toLinearMap.comp (delta d e) = (PointPair.seqδ φ S hS).comp (q₀).toLinearMap := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SDELTA BODY ENTRY; FINBASIS EXT BEGIN"
      err.flush
    apply (Module.finBasis ℂ (VQ)).ext
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SDELTA FINBASIS EXT RETURNED"
      err.flush
    intro i
    let x := Module.finBasis ℂ (VQ) i
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SDELTA BASIS VECTOR BOUND; ORIGINAL KAPPA H1 CHANGE BEGIN"
      err.flush
    change ArithCoh.TwistGeneration.cohomologyLinearMap φ κ 1 ((compatiblePoint% arithmeticPointH1) C.toProjectiveFlatRelativeCurve σ A₀ hA
      ((originalCompatibleArithmeticH1Left C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _
        (originalDoubleFiniteH1 (K := K) (M).d (Submodule.Quotient.mk (e x))))) = _
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SDELTA KAPPA H1 CHANGE RETURNED; ORIGINAL DOUBLE READBACK REWRITE BEGIN"
      err.flush
    have hQuotient := originalDoubleFiniteH1_mk
      (R := 𝓞 K) (K := K) (P := (M).P0) (Q := (M).P1) (M).d (e x)
    have hCancel := originalDoubleCancel_natural
      (R := 𝓞 K) (K := K) (P := Q₀) (Q := (M).P1)
      (ExtensionModel.finiteExtension T M) x
    have hConnectingInput := hQuotient.trans
      (congrArg ((LinearMap.range (M).d).mkQ.baseChange ℂ) hCancel)
    refine (congrArg (ArithCoh.TwistGeneration.cohomologyLinearMap φ κ 1)
      (congrArg
        ((compatiblePoint% arithmeticPointH1) C.toProjectiveFlatRelativeCurve σ A₀ hA)
        (congrArg
          ((originalCompatibleArithmeticH1Left C.toProjectiveFlatRelativeCurve E N hN M).baseChange
            (𝓞 K) ℂ _ _) hConnectingInput))).trans ?_
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SDELTA READBACK REWRITE RETURNED; BASECHANGE COMPOSITE IDENTITY BEGIN"
      err.flush
    have hcomp : (LinearMap.range (M).d).mkQ.baseChange ℂ
        ((ExtensionModel.finiteExtension T M).baseChange ℂ
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ x)) =
        ((LinearMap.range (M).d).mkQ.comp (ExtensionModel.finiteExtension T M)).baseChange ℂ
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ x) := by
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "GENERATOR125 SDELTA COMPOSITE BODY ENTRY; BASECHANGE COMP REWRITE BEGIN"
        err.flush
      have hcompValue := LinearMap.congr_fun
        (LinearMap.baseChange_comp (R := 𝓞 K) (A := ℂ)
          (f := ExtensionModel.finiteExtension T M) (g := (LinearMap.range (M).d).mkQ))
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ x)
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "GENERATOR125 SDELTA BASECHANGE COMP REWRITE RETURNED; RFL BEGIN"
        err.flush
      exact hcompValue.symm
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SDELTA COMPOSITE IDENTITY RETURNED; INTEGRAL CONNECTING REWRITE BEGIN"
      err.flush
    have hConnectingLift := congrArg
      ((originalCompatibleArithmeticH1Left C.toProjectiveFlatRelativeCurve E N hN M).baseChange
        (𝓞 K) ℂ _ _) hcomp
    have hIntegral := compatibleIntegralConnecting_baseChange
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ x)
    refine (congrArg (ArithCoh.TwistGeneration.cohomologyLinearMap φ κ 1)
      (congrArg
        ((compatiblePoint% arithmeticPointH1) C.toProjectiveFlatRelativeCurve σ A₀ hA)
        (hConnectingLift.trans hIntegral))).trans ?_
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SDELTA INTEGRAL REWRITE RETURNED; ORIGINAL CONNECTING SQUARE APPLICATION BEGIN"
      err.flush
    exact LinearMap.congr_fun (compatibleConnecting% C.toProjectiveFlatRelativeCurve σ E N hN).symm
      ((originalCompatibleArithmeticH0Quotient C.toProjectiveFlatRelativeCurve E N).baseChange (𝓞 K) ℂ _ _
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ x))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 SDELTA BASIS SQUARE RETURNED; SH BASIS SQUARE BEGIN"
    err.flush
  have sh : (z₁).toLinearMap.comp (h d e) = (PointPair.seqF φ S 1).comp (a₁).toLinearMap := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SH BODY ENTRY; FINBASIS EXT BEGIN"
      err.flush
    apply (Module.finBasis ℂ (leftH1 d)).ext
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SH FINBASIS EXT RETURNED"
      err.flush
    intro i
    let x := Module.finBasis ℂ (leftH1 d) i
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SH BASIS VECTOR BOUND; HP BEGIN"
      err.flush
    have hp : originalCompatibleProductH1 T M (h d e x) =
        (originalComplexConeHom (K := K) (ExtensionModel.finiteInjection T M)).H1map x := by
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "GENERATOR125 SH HP BODY ENTRY; QUOTIENT INDUCTION BEGIN"
        err.flush
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        run_tac do
          let err ← IO.getStderr
          err.putStrLn "GENERATOR125 SH QUOTIENT REPRESENTATIVE BOUND; ORIGINAL H1 PRODUCT SIMP BEGIN"
          err.flush
        simp only [h_mk,originalCompatibleProductH1_mk,TwoTermHom.H1map_mk,
          originalComplexConeHom,originalConeScalarExtensionHom,
          ExtensionModel.finiteInjection,ExtensionModel.finiteSequence,
          ExtensionModel.finiteRow1,LinearMap.baseChange_id,LinearMap.id_apply]
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SH HP RETURNED; ORIGINAL FINITE POINT CHANGE BEGIN"
      err.flush
    change originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve N hN B₀ σ _ = _
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SH FINITE POINT CHANGE RETURNED; HP REWRITE BEGIN"
      err.flush
    refine (congrArg
      (originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve N hN B₀ σ) hp).trans ?_
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SH HP REWRITE RETURNED; ORIGINAL ARITHMETIC POINT CHANGE BEGIN"
      err.flush
    change (compatiblePoint% arithmeticPointH1) C.toProjectiveFlatRelativeCurve σ N hN
        ((originalCompatibleArithmeticH1Middle C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _
          (originalDoubleFiniteH1 (K := K) (ExtensionModel.differential T M)
            ((originalComplexConeHom (K := K) (ExtensionModel.finiteInjection T M)).H1map x))) = _
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SH ARITHMETIC POINT CHANGE RETURNED; DOUBLE FINITE NATURALITY AND BASECHANGE REWRITE BEGIN"
      err.flush
    have hDouble := originalDoubleFiniteH1_naturality
      (R := 𝓞 K) (K := K)
      (P0 := (M).P0) (P1 := (M).P1)
      (Q0 := (M).P0 × Q₀) (Q1 := (M).P1)
      («d» := (M).d) (d' := ExtensionModel.differential T M)
      (ExtensionModel.finiteInjection T M) x
    have hDoubleLift := congrArg
      ((originalCompatibleArithmeticH1Middle C.toProjectiveFlatRelativeCurve E N hN M).baseChange
        (𝓞 K) ℂ _ _) hDouble
    have hIntegral := compatibleIntegralLast_baseChange
      (originalDoubleFiniteH1 (R := 𝓞 K) (K := K) (M).d x)
    refine (congrArg
      ((compatiblePoint% arithmeticPointH1) C.toProjectiveFlatRelativeCurve σ N hN)
      (hDoubleLift.trans hIntegral)).trans ?_
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR125 SH NATURALITY REWRITE RETURNED; ORIGINAL ARITHMETIC H1 INCLUSION APPLICATION BEGIN"
      err.flush
    exact LinearMap.congr_fun ((compatibleInclusion% actualArithmeticPointH1_inclusion) C.toProjectiveFlatRelativeCurve σ E N hN)
      ((originalCompatibleArithmeticH1Left C.toProjectiveFlatRelativeCurve E N hN M).baseChange (𝓞 K) ℂ _ _
        (originalDoubleFiniteH1 (K := K) (M).d x))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR125 SH BASIS SQUARE RETURNED; EXISTING NATURALITY APPLICATION BEGIN"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "GENERATOR136 EXPECTED ORIGINAL WRAPPER MAP TYPE BEGIN"
    err.flush
  have hNatural :
      (insertion d e).trans (cohomologyExteriorTransport z₀ z₁) =
        (TensorProduct.congr (cohomologyExteriorTransport a₀ a₁)
          (topExteriorTransport q₀)).trans (sequenceImageInsertion φ S hS) := by
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR136 EXPECTED MAP TYPE RETURNED; BODY ENTRY; ORIGINAL FINITE INSERTION UNFOLD BEGIN"
      err.flush
    unfold ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.insertion
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR136 ORIGINAL FINITE INSERTION UNFOLD RETURNED; ORIGINAL SEQUENCE INSERTION UNFOLD BEGIN"
      err.flush
    unfold ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality.sequenceImageInsertion
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR136 ORIGINAL SEQUENCE INSERTION UNFOLD RETURNED; SAME NATURALITY SPECIALIZATION BEGIN"
      err.flush
    exact imageFiveTermInsertion_naturality
      (f d e) (q d e) (delta d e) (h d e)
      (PointPair.seqF φ S 0) (PointPair.seqG φ S 0)
      (PointPair.seqδ φ S hS) (PointPair.seqF φ S 1)
      (f_injective d e) (f_q_exact d e) (q_delta_exact d e)
      (delta_h_exact d e) (h_surjective d e)
      (PointPair.seqF_zero_injective φ S hS) (PointPair.seqFG_exact φ S hS 0)
      (PointPair.seqGδ_exact φ S hS) (PointPair.seqδF_exact φ S hS)
      (PointPair.seqF_one_surjective φ S hS) a₀ z₀ q₀ a₁ z₁
      sf sq sδ sh
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "GENERATOR136 SAME NATURALITY SPECIALIZATION RETURNED"
      err.flush
  exact hNatural

end ArithCoh.Faltings.RiemannRochConstruction

/- Export-time library-suggestion bookkeeping (`symbolFrequency`) folds over every theorem
type of this module; on these types it does not terminate in practice. Excluding the
namespace from premise selection affects only library suggestions, not any declaration. -/
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RiemannRochConstruction"
