import FaltingsRRActualCompatibleProductCohomology
import FaltingsRRActualCompatibleDoubleReadbacks
import FaltingsRRActualArithmeticQuotientPoint
import FaltingsRRActualFinitePointCohomology
import FaltingsRROriginalOrderedRetainedGenerator

/-! SOURCE ONLY / UNCOMPILED. The four arrows are the SAME original
geometric inclusion, restriction, Ext connecting map and H1 inclusion.
The finite-to-arithmetic squares use the actual augmentation and smart
Snake lift. The arithmetic-to-point squares use the original δ/H0 owners.
There is no assumed square, replacement point row, or H1 vanishing premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open ArithCoh.DRR.ComplexComparison ArithCoh.FiniteHermitian
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration
local macro "compatiblePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "compatibleInclusion%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "compatibleProjection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjectionSquare)
local macro "compatibleConnecting%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalKappaLambdaAssembly
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalConnectingSquare)
local macro "compatibleTransportTrans%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalOrderedRetainedGenerator
    `ArithCoh.Faltings.RiemannRochConstruction.retainedCohomologyTransport_trans)
namespace ArithCoh.Faltings.RiemannRochConstruction
open OriginalCompatibleExtension
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (M : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (twistDown E.ι N)))
  (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "A₀" => twistDown E.ι N
local notation "hA" => locallyRankOne_twistDown E.ι N E.cartier hN
local notation "Q₀" => TwoTermH0 (commonCechTruncation C₀ (restrictQuot E.ι N))
local instance : Module.Projective (𝓞 K) Q₀ := curveInsertionQuotientH0_projective C₀ E N hN
local instance : Module.Finite (𝓞 K) Q₀ := curveInsertionQuotientH0_finite C₀ E N hN
local instance : Subsingleton (TwoTermH1 (commonCechTruncation C₀ (restrictQuot E.ι N))) :=
  curveInsertionQuotientH1_subsingleton C₀ E N hN
local notation "T" => curveInsertionExact C₀ E N hN
local notation "B₀" => curveInsertionMiddleModel C₀ E N hN M
local notation "d" => complexDifferential (K := K) M.d
local notation "e" => complexDifferential (K := K) (ExtensionModel.finiteExtension T M)
local notation "D" => complexDifferential (K := K) (ExtensionModel.differential T M)
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ι" => arithmeticComplexSupportInclusion C₀ σ E
local notation "L" => complexLine C₀ σ N
local notation "S" => insertionSequence ι L
local notation "κ" => arithmeticOriginalKernelSheafMap C₀ σ E N
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L) :=
  closedImmersion_unit_epi ι L (complexLine_locallyRankOne C₀ σ N hN)
local notation "hS" => kernelSequence_shortExact ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L)

/-- Original finite H0, original base change, then actual κ0. -/
def originalCompatiblePointH0Left :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH0 d ≃ₗ[ℂ] HR φ (S).X₁ 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalRRFiniteModelPointH0 C₀ A₀ hA M σ).trans
    (LinearEquiv.ofBijective (cohomologyLinearMap φ κ 0)
      (arithmeticOriginalKernelCohomology_bijective C₀ σ E N hN).1)

/-- Original FULL finite H1, original base change, then actual κ1. -/
def originalCompatiblePointH1Left :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH1 d ≃ₗ[ℂ] HR φ (S).X₁ 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalRRFiniteModelPointH1 C₀ A₀ hA M σ).trans
    (LinearEquiv.ofBijective (cohomologyLinearMap φ κ 1)
      (arithmeticOriginalKernelCohomology_bijective C₀ σ E N hN).2)

/-- The product cochain coordinate followed by the actual compatible
middle augmentation. No independent middle-model comparison occurs here. -/
def originalCompatiblePointH0Middle :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH0 ((d).coprod e) ≃ₗ[ℂ] HR φ (S).X₂ 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalCompatibleProductH0 T M).trans (originalRRFiniteModelPointH0 C₀ N hN B₀ σ)

def originalCompatiblePointH1Middle :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH1 ((d).coprod e) ≃ₗ[ℂ] HR φ (S).X₂ 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalCompatibleProductH1 T M).trans (originalRRFiniteModelPointH1 C₀ N hN B₀ σ)

/-- These are literally the fixed left point maps followed by original κ,
so exterior composition uses the already fixed kernel determinant map. -/
theorem originalCompatiblePointLeft_transport :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cohomologyExteriorTransport (originalCompatiblePointH0Left C E N hN M σ)
      (originalCompatiblePointH1Left C E N hN M σ) =
      (cohomologyExteriorTransport (originalRRFiniteModelPointH0 C₀ A₀ hA M σ)
        (originalRRFiniteModelPointH1 C₀ A₀ hA M σ)).trans
        (arithmeticOriginalKernelPointLambdaEquiv C₀ σ E N hN) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact compatibleTransportTrans% _ _ _ _

/-- Small same-map scalar-extension equality, with the actual first arrow. -/
private theorem compatibleIntegralFirst_baseChange
    (x : ℂ ⊗[𝓞 K] TwoTermH0 M.d) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCompatibleArithmeticH0Middle C₀ E N hN M).baseChange (𝓞 K) ℂ _ _
      (((ExtensionModel.finiteInjection T M).H0map.baseChange ℂ) x) =
    (originalImageInclusion C₀ E N 0).baseChange ℂ
      ((originalCompatibleArithmeticH0Left C₀ E N M).baseChange (𝓞 K) ℂ _ _ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x => simp only [LinearMap.baseChange_tmul,LinearEquiv.baseChange_tmul,
      originalCompatibleArithmetic_inclusion0]

private theorem compatibleIntegralLast_baseChange
    (x : ℂ ⊗[𝓞 K] TwoTermH1 M.d) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCompatibleArithmeticH1Middle C₀ E N hN M).baseChange (𝓞 K) ℂ _ _
      (((ExtensionModel.finiteInjection T M).H1map.baseChange ℂ) x) =
    (originalImageInclusion C₀ E N 1).baseChange ℂ
      ((originalCompatibleArithmeticH1Left C₀ E N hN M).baseChange (𝓞 K) ℂ _ _ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x => simp only [LinearMap.baseChange_tmul,LinearEquiv.baseChange_tmul,
      originalCompatibleArithmetic_inclusion1]

private theorem compatibleIntegralProjection_baseChange
    (x : ℂ ⊗[𝓞 K] TwoTermH0 (ExtensionModel.differential T M)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCompatibleArithmeticH0Quotient C₀ E N).baseChange (𝓞 K) ℂ _ _
      ((((ExtensionModel.finiteRow0 (dC := commonCechTruncation C₀ (restrictQuot E.ι N)) M).q).comp
        (LinearMap.ker (ExtensionModel.differential T M)).subtype).baseChange ℂ x) =
    (originalImageRestriction C₀ E N).baseChange ℂ
      ((originalCompatibleArithmeticH0Middle C₀ E N hN M).baseChange (𝓞 K) ℂ _ _ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
    simp only [LinearMap.baseChange_tmul,LinearEquiv.baseChange_tmul]
    exact congrArg (fun t => z ⊗ₜ[𝓞 K] t) (originalCompatibleArithmetic_projection C₀ E N hN M x)

private theorem compatibleIntegralConnecting_baseChange (x : ℂ ⊗[𝓞 K] Q₀) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCompatibleArithmeticH1Left C₀ E N hN M).baseChange (𝓞 K) ℂ _ _
      (((LinearMap.range M.d).mkQ.comp (ExtensionModel.finiteExtension T M)).baseChange ℂ x) =
    (originalImageConnecting C₀ E N hN).baseChange ℂ
      ((originalCompatibleArithmeticH0Quotient C₀ E N).baseChange (𝓞 K) ℂ _ _ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
    simp only [LinearMap.baseChange_tmul,LinearEquiv.baseChange_tmul]
    exact congrArg (fun t => z ⊗ₜ[𝓞 K] t) (originalCompatibleArithmetic_connecting C₀ E N hN M x)

section ActualFourArrows
-- Only the caller's existing cochain inner products are used to spell its
-- already defined finite row. No new norm is chosen for any geometric line.
variable
  [NormedAddCommGroup (complexTerm (R := 𝓞 K) (K := K) M.P0)]
  [NormedAddCommGroup (complexTerm (R := 𝓞 K) (K := K) M.P1)]
  [NormedAddCommGroup (complexTerm (R := 𝓞 K) (K := K) (TwoTermH0 (commonCechTruncation (C.toProjectiveFlatRelativeCurve) (restrictQuot E.ι N))))]
  [InnerProductSpace ℂ (complexTerm (R := 𝓞 K) (K := K) M.P0)]
  [InnerProductSpace ℂ (complexTerm (R := 𝓞 K) (K := K) M.P1)]
  [InnerProductSpace ℂ (complexTerm (R := 𝓞 K) (K := K) (TwoTermH0 (commonCechTruncation (C.toProjectiveFlatRelativeCurve) (restrictQuot E.ι N))))]
  [FiniteDimensional ℂ (complexTerm (R := 𝓞 K) (K := K) M.P0)]
  [FiniteDimensional ℂ (complexTerm (R := 𝓞 K) (K := K) M.P1)]
  [FiniteDimensional ℂ (complexTerm (R := 𝓞 K) (K := K) (TwoTermH0 (commonCechTruncation (C.toProjectiveFlatRelativeCurve) (restrictQuot E.ι N))))]
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap (C.toProjectiveFlatRelativeCurve)))

include hSmooth in
 theorem originalCompatiblePoint_inclusion0 (x : H0 d) :
    originalCompatiblePointH0Middle C E N hN M σ (f d e x) =
      PointPair.seqF φ S 0 (originalCompatiblePointH0Left C E N hN M σ x) := by
  have hp : originalCompatibleProductH0 T M (f d e x) =
      (originalComplexConeHom (K := K) (ExtensionModel.finiteInjection T M)).H0map x := by
    apply Subtype.ext
    exact originalCompatibleProduct_inl T M x.val
  change originalRRFiniteModelPointH0 C₀ N hN B₀ σ _ = _
  rw [hp]
  change (compatiblePoint% arithmeticPointH0) C₀ σ N hN
      ((originalCompatibleArithmeticH0Middle C₀ E N hN M).baseChange (𝓞 K) ℂ _ _
        (originalDoubleFiniteH0 (K := K) (ExtensionModel.differential T M)
          ((originalComplexConeHom (K := K) (ExtensionModel.finiteInjection T M)).H0map x))) = _
  rw [originalDoubleFiniteH0_naturality,compatibleIntegralFirst_baseChange]
  exact LinearMap.congr_fun ((compatibleInclusion% actualArithmeticPointH0_inclusion) C₀ σ E N hN)
    ((originalCompatibleArithmeticH0Left C₀ E N M).baseChange (𝓞 K) ℂ _ _
      (originalDoubleFiniteH0 (K := K) M.d x))

include hSmooth in
 theorem originalCompatiblePoint_projection (x : H0 (middleDifferential d e)) :
    originalArithmeticQuotientPointH0 C E N hN σ (q d e x) =
      PointPair.seqG φ S 0 (originalCompatiblePointH0Middle C E N hN M σ x) := by
  let y := originalCompatibleProductH0 T M x
  let r := (ExtensionModel.finiteRow0 (dC := commonCechTruncation C₀ (restrictQuot E.ι N)) M).q
  have hp : q d e x = complexDifferential (K := K) r y.val := by
    have hh := originalCompatibleProduct_snd T M y.val
    simpa only [y,originalCompatibleProductH0_val,LinearEquiv.apply_symm_apply,q,LinearMap.comp_apply,
      LinearMap.snd_apply] using hh
  change arithmeticOriginalQuotientH0 C₀ σ E N hN
    ((originalCompatibleArithmeticH0Quotient C₀ E N).baseChange (𝓞 K) ℂ _ _
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ (q d e x))) = _
  rw [hp,originalDoubleCancel_natural,originalDoubleFiniteH0_subtype]
  have hcomp : r.baseChange ℂ
      (((LinearMap.ker (ExtensionModel.differential T M)).subtype).baseChange ℂ
        (originalDoubleFiniteH0 (K := K) (ExtensionModel.differential T M) y)) =
      (r.comp (LinearMap.ker (ExtensionModel.differential T M)).subtype).baseChange ℂ
        (originalDoubleFiniteH0 (K := K) (ExtensionModel.differential T M) y) := by
    rw [LinearMap.baseChange_comp]
    rfl
  rw [hcomp,compatibleIntegralProjection_baseChange]
  exact LinearMap.congr_fun (compatibleProjection% C₀ σ E N hN).symm
    ((originalCompatibleArithmeticH0Middle C₀ E N hN M).baseChange (𝓞 K) ℂ _ _
      (originalDoubleFiniteH0 (K := K) (ExtensionModel.differential T M) y))

include hSmooth in
 theorem originalCompatiblePoint_connecting
    (x : complexTerm (R := 𝓞 K) (K := K) Q₀) :
    originalCompatiblePointH1Left C E N hN M σ (delta d e x) =
      PointPair.seqδ φ S hS (originalArithmeticQuotientPointH0 C E N hN σ x) := by
  change cohomologyLinearMap φ κ 1 ((compatiblePoint% arithmeticPointH1) C₀ σ A₀ hA
    ((originalCompatibleArithmeticH1Left C₀ E N hN M).baseChange (𝓞 K) ℂ _ _
      (originalDoubleFiniteH1 (K := K) M.d (Submodule.Quotient.mk (e x))))) = _
  rw [originalDoubleFiniteH1_mk,originalDoubleCancel_natural]
  have hcomp : (LinearMap.range M.d).mkQ.baseChange ℂ
      ((ExtensionModel.finiteExtension T M).baseChange ℂ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ x)) =
      ((LinearMap.range M.d).mkQ.comp (ExtensionModel.finiteExtension T M)).baseChange ℂ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ x) := by
    rw [LinearMap.baseChange_comp]
    rfl
  rw [hcomp,compatibleIntegralConnecting_baseChange]
  exact LinearMap.congr_fun (compatibleConnecting% C₀ σ E N hN).symm
    ((originalCompatibleArithmeticH0Quotient C₀ E N).baseChange (𝓞 K) ℂ _ _
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀ x))

include hSmooth in
 theorem originalCompatiblePoint_inclusion1 (x : leftH1 d) :
    originalCompatiblePointH1Middle C E N hN M σ (h d e x) =
      PointPair.seqF φ S 1 (originalCompatiblePointH1Left C E N hN M σ x) := by
  have hp : originalCompatibleProductH1 T M (h d e x) =
      (originalComplexConeHom (K := K) (ExtensionModel.finiteInjection T M)).H1map x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [h_mk,originalCompatibleProductH1_mk,TwoTermHom.H1map_mk,
        originalComplexConeHom,originalConeScalarExtensionHom,
        ExtensionModel.finiteInjection,ExtensionModel.finiteSequence,
        ExtensionModel.finiteRow1,LinearMap.baseChange_id,LinearMap.id_apply]
  change originalRRFiniteModelPointH1 C₀ N hN B₀ σ _ = _
  rw [hp]
  change (compatiblePoint% arithmeticPointH1) C₀ σ N hN
      ((originalCompatibleArithmeticH1Middle C₀ E N hN M).baseChange (𝓞 K) ℂ _ _
        (originalDoubleFiniteH1 (K := K) (ExtensionModel.differential T M)
          ((originalComplexConeHom (K := K) (ExtensionModel.finiteInjection T M)).H1map x))) = _
  rw [originalDoubleFiniteH1_naturality,compatibleIntegralLast_baseChange]
  exact LinearMap.congr_fun ((compatibleInclusion% actualArithmeticPointH1_inclusion) C₀ σ E N hN)
    ((originalCompatibleArithmeticH1Left C₀ E N hN M).baseChange (𝓞 K) ℂ _ _
      (originalDoubleFiniteH1 (K := K) M.d x))

end ActualFourArrows
end ArithCoh.Faltings.RiemannRochConstruction
