import FaltingsRRActualCompatiblePointRow
import FaltingsRRActualCompatibleScalarExtension
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRRActualCompatibleMiddlePoint
import FaltingsRROriginalOrderedRetainedGenerator

/-! PRIVATE UNCOMPILED SOURCE ASSEMBLY. This is the actual original integral
arithmeticInsertion, not a scalar-defined replacement. The fixed original
point lambda, actual quotient lattice, independent-middle normalized cone,
and actual four geometric row arrows are composed below. The only scalar
is the computed Koszul sign. Both original full H1 groups remain.

The exact imported original point-row and middle contraction owners now
have concrete source bodies. This composition remains UNCOMPILED, and its
source dependencies have not been jointly validated. No acceptance is claimed. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open scoped Classical TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.FiniteHermitian ArithCoh.DRR.Divisor
open ArithCoh.DRR.ComplexComparison ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
local macro "insertionPointCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointDeterminant04
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
open OriginalCompatibleExtension
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "A₀" => twistDown E.ι N
local notation "hA" => locallyRankOne_twistDown E.ι N E.cartier hN
local notation "M" => commonCechFiniteModel C₀ A₀ hA
local notation "T" => curveInsertionExact C₀ E N hN
local notation "B" => curveInsertionMiddleModel C₀ E N hN M
local notation "Q₀" => TwoTermH0 (commonCechTruncation C₀ (restrictQuot E.ι N))
local notation "p₀" => integralDeterminantData (𝓞 K) K (M).P0
local notation "p₁" => integralDeterminantData (𝓞 K) K (M).P1
local notation "b₀" => integralDeterminantData (𝓞 K) K ((M).P0 × Q₀)
local notation "c₀" => curveInsertionQuotientData C₀ E N hN
local instance : Module.Projective (𝓞 K) Q₀ := curveInsertionQuotientH0_projective C₀ E N hN
local instance : Module.Finite (𝓞 K) Q₀ := curveInsertionQuotientH0_finite C₀ E N hN
local instance : Subsingleton (TwoTermH1 (commonCechTruncation C₀ (restrictQuot E.ι N))) :=
  curveInsertionQuotientH1_subsingleton C₀ E N hN
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) (M).P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) (M).P1
local notation "VQ" => complexTerm (R := 𝓞 K) (K := K) Q₀
local notation "VB" => complexTerm (R := 𝓞 K) (K := K) ((M).P0 × Q₀)
local instance : InnerProductSpace.Core ℂ V₀ :=
  (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis p₀)
local instance : InnerProductSpace.Core ℂ V₁ :=
  (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis p₁)
local instance : InnerProductSpace.Core ℂ VQ :=
  (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis c₀)
local instance : InnerProductSpace.Core ℂ VB :=
  (insertionPointCore% originalFiniteCoordinateCore) (complexTermBasis b₀)
local instance : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup VQ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup VB := InnerProductSpace.Core.toNormedAddCommGroup
local instance : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ VQ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ VB := InnerProductSpace.ofCore _
local notation "d" => complexDifferential (K := K) (M).d
local notation "e" => complexDifferential (K := K) (ExtensionModel.finiteExtension T M)
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ι" => arithmeticComplexSupportInclusion C₀ σ E
local notation "L" => complexLine C₀ σ N
local notation "hL" => complexLine_locallyRankOne C₀ σ N hN
local notation "S" => insertionSequence ι L
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L) :=
  closedImmersion_unit_epi ι L hL
local notation "hS" => kernelSequence_shortExact ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L)
local notation "a₀" => originalCompatiblePointH0Left C E N hN M σ
local notation "a₁" => originalCompatiblePointH1Left C E N hN M σ
local notation "z₀" => originalCompatiblePointH0Middle C E N hN M σ
local notation "z₁" => originalCompatiblePointH1Middle C E N hN M σ
local notation "q₀" => originalArithmeticQuotientPointH0 C E N hN σ
local instance : FiniteDimensional ℂ (HR φ (S).X₁ 0) := Module.Finite.equiv a₀
local instance : FiniteDimensional ℂ (HR φ (S).X₁ 1) := Module.Finite.equiv a₁
local instance : FiniteDimensional ℂ (HR φ (S).X₂ 0) := Module.Finite.equiv z₀
local instance : FiniteDimensional ℂ (HR φ (S).X₂ 1) := Module.Finite.equiv z₁
local instance : FiniteDimensional ℂ (HR φ (S).X₃ 0) := Module.Finite.equiv q₀
local instance : Subsingleton (HR φ (S).X₃ 1) :=
  arithmeticComplexQuotientH1_subsingleton C₀ σ E N hN

/-- The explicit sign of the actual compatible extension. It is not a
comparison parameter. Its modulus is one without any parity assumption. -/
def originalArithmeticInsertionKoszulExponent : ℕ :=
  Module.finrank ℂ (U d e) * Module.finrank ℂ (leftH1 d) + Module.finrank ℂ (J d e)

/-- The already fixed original input coordinate and original quotient map. -/
def originalArithmeticInsertionPointInput :
    (ℂ ⊗[𝓞 K] (arithmeticLambdaLine C A₀ hA ⊗[𝓞 K]
      ((curveAcyclicQuotientData C₀ E N (hN := hN)).lattice : Submodule (𝓞 K) K))) ≃ₗ[ℂ]
    (pointLambda C₀ σ (S).X₁ ⊗[ℂ] TopExterior (HR φ (S).X₃ 0)) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange (𝓞 K) ℂ _ _).trans
    (TensorProduct.congr
      ((originalArithmeticPointLambdaEquiv C A₀ hA σ).trans
        (arithmeticOriginalKernelPointLambdaEquiv C₀ σ E N hN))
      (originalArithmeticQuotientPointExterior C E N hN σ))

private theorem originalCompatiblePointInsertion_naturality
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C₀)) :
    (insertion d e).trans (cohomologyExteriorTransport z₀ z₁) =
      (TensorProduct.congr (cohomologyExteriorTransport a₀ a₁)
        (topExteriorTransport q₀)).trans (sequenceImageInsertion φ S hS) := by
  exact imageFiveTermInsertion_naturality
    (f d e) (q d e) (delta d e) (h d e)
    (PointPair.seqF φ S 0) (PointPair.seqG φ S 0)
    (PointPair.seqδ φ S hS) (PointPair.seqF φ S 1)
    (f_injective d e) (f_q_exact d e) (q_delta_exact d e)
    (delta_h_exact d e) (h_surjective d e)
    (PointPair.seqF_zero_injective φ S hS) (PointPair.seqFG_exact φ S hS 0)
    (PointPair.seqGδ_exact φ S hS) (PointPair.seqδF_exact φ S hS)
    (PointPair.seqF_one_surjective φ S hS) a₀ z₀ q₀ a₁ z₁
    (by ext x; exact originalCompatiblePoint_inclusion0 C E N hN M σ hSmooth x)
    (by ext x; exact originalCompatiblePoint_projection C E N hN M σ hSmooth x)
    (by ext x; exact originalCompatiblePoint_connecting C E N hN M σ hSmooth x)
    (by ext x; exact originalCompatiblePoint_inclusion1 C E N hN M σ hSmooth x)

/-- The left cohomology coordinate is the fixed arithmetic point lambda,
followed by its ORIGINAL kappa map, not a newly chosen kernel equivalence. -/
private theorem originalCompatiblePointInput_eq :
    (originalCompatibleInputExterior M p₀ p₁ c₀).trans
      ((TensorProduct.congr (cohomologyContraction d) (LinearEquiv.refl ℂ _)).trans
        (TensorProduct.congr (cohomologyExteriorTransport a₀ a₁)
          (topExteriorTransport q₀))) =
      originalArithmeticInsertionPointInput C E N hN σ := by
  apply LinearEquiv.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z v =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul a b =>
      simp only [originalCompatibleInputExterior, originalArithmeticInsertionPointInput,
        LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      congr 1
      · rw [originalArithmeticPointLambdaEquiv_cohomologyCoordinate]
        change cohomologyExteriorTransport a₀ a₁
            (originalIntegralCohomologyCoordinate p₀ p₁ (M).d (z ⊗ₜ[𝓞 K] a)) = _
        rw [originalCompatiblePointLeft_transport]
        rfl
      · rfl

/-- Literal scalar extension of arithmeticInsertion to the ORIGINAL
geometric five-term point insertion, retaining its computed Koszul sign.
No metric, determinant-square, recurrence or trace hypothesis is supplied. -/
theorem originalArithmeticInsertion_point
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C₀))
    (x : ℂ ⊗[𝓞 K] (arithmeticLambdaLine C A₀ hA ⊗[𝓞 K]
      ((curveAcyclicQuotientData C₀ E N (hN := hN)).lattice : Submodule (𝓞 K) K))) :
    originalArithmeticPointLambdaEquiv C N hN σ
      ((arithmeticInsertion C E N hN).baseChange (𝓞 K) ℂ _ _ x) =
      (-1 : ℂ)^(originalArithmeticInsertionKoszulExponent C E N hN σ) •
        sequenceImageInsertion φ S hS (originalArithmeticInsertionPointInput C E N hN σ x) := by
  let y := (ExtensionModel.compatibleInsertion T M p₀ p₁ b₀ c₀).baseChange (𝓞 K) ℂ _ _ x
  have hm := LinearEquiv.congr_fun
    (originalModelDeterminantComparison_canonical_point C N hN B σ b₀ p₁) y
  have hp := LinearEquiv.congr_fun
    (originalCompatibleMiddle_point C E N hN M σ p₁ b₀) y
  have hc := originalCompatibleInsertion_cohomology T M p₀ p₁ b₀ c₀ x
  have hn := LinearEquiv.congr_fun
    (originalCompatiblePointInsertion_naturality C E N hN σ hSmooth)
    ((TensorProduct.congr (cohomologyContraction d) (LinearEquiv.refl ℂ _))
      (originalCompatibleInputExterior M p₀ p₁ c₀ x))
  have hi := LinearEquiv.congr_fun (originalCompatiblePointInput_eq C E N hN σ) x
  simp only [LinearEquiv.trans_apply] at hm hp hn hi
  change originalArithmeticPointLambdaEquiv C N hN σ
    (((ExtensionModel.compatibleInsertion T M p₀ p₁ b₀ c₀).trans
      (modelDeterminantComparison B (commonCechFiniteModel C₀ N hN) b₀ p₁
        (integralDeterminantData (𝓞 K) K (commonCechFiniteModel C₀ N hN).P0)
        (integralDeterminantData (𝓞 K) K (commonCechFiniteModel C₀ N hN).P1))).baseChange
          (𝓞 K) ℂ _ _ x) = _
  rw [LinearEquiv.baseChange_trans, LinearEquiv.trans_apply, hm, ← hp]
  change cohomologyExteriorTransport z₀ z₁
    (cohomologyContraction (middleDifferential d e)
      (originalCompatibleMiddleExterior M p₁ b₀ y)) = _
  rw [hc, map_smul, hn, hi]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
