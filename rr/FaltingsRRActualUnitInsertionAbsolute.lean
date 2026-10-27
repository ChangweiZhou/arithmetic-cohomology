import FaltingsRRActualPairedSuffixNorm
import FaltingsRRActualUnitOrderedGreenFactor
import FaltingsRRActualRetainedSupportEvaluation
import FaltingsRROriginalOrderedRetainedGenerator
import Mathlib.Tactic.LinearCombination

/-! SOURCE ONLY / UNCOMPILED. Absolute scalar left by the SAME suffix
insertion proof. The quotient exterior is evaluated through the original
support map. The numerical Green factor is recorded, not renormalized. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct
local macro "pairedNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local notation "f" => complexFibreMap C σ
local notation "φ" => baseHom f
local notation "Pt" => ComplexRationalPoint C σ
local instance : IsProper f := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 f :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth


local instance (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) (ss : List Pt) :
    FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
  (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss).finiteDimensional_of_finite
local instance : TopologicalSpace Pt := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Absolute original insertion on the same recursively adapted generator. -/
theorem actualRRSuffixInsertion_absolute_basis
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (c : ∀ p : Pt, GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (w : Pt → ℝ) (hw : ∀ p, 0 < w p)
    (η : (pairedNorm% actualRRNormPacket) C σ N)
    (ss : List Pt) (hss : ss.Nodup)
    (z : pointLambda C σ (iteratedKernel f N ss)) :
    let CN := fun p => geometricFibreWeightedHermitianCore N p.val (c p) (w p) (hw p)
    let L := fun p => actualRRWeightedPointCoordinate C σ p (c p) (w p)
    let down := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN CN η ss hss
    let u := topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss)
    η.val (actualRRSuffixInsertion C σ hSmooth N hN ss (z ⊗ₜ[ℂ] u)) =
      down.val z * ‖actualRREvaluatedSuffixForm C σ hSmooth N hN L ss u‖ *
        actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss := by
  let CN := fun p => geometricFibreWeightedHermitianCore N p.val (c p) (w p) (hw p)
  let L := fun p => actualRRWeightedPointCoordinate C σ p (c p) (w p)
  induction ss generalizing z with
  | nil =>
      simp only [actualRRAdaptedSuffixBasis, actualRRSuffixInsertion_empty,
        pairedNorm% actualRROrderedDownNorm, actualRREvaluatedSuffixForm,
        actualRRSuffixTopEvaluation, originalEvaluatedTopForm_empty, norm_one,
        actualRRUnitOrderedGreenFactor_nil, mul_one]
  | cons p ss ih =>
      have hs := (List.nodup_cons.mp hss).2
      have hp := (List.nodup_cons.mp hss).1
      let NN := iteratedKernel f N ss
      let hNN := iteratedKernel_locallyRankOne f N hN ss
      letI : FiniteDimensional ℂ (pointH C σ NN 0) := complexFibre_line_cohomology_finite C σ NN hNN 0
      letI : FiniteDimensional ℂ (pointH C σ NN 1) := complexFibre_line_cohomology_finite C σ NN hNN 1
      let a := actualRRSuffixHeadBasis C σ hSmooth N hN p ss
      let v := supportedH0PointFibre f p.val p.property NN (a 0)
      let κ := coreNorm ((pairedNorm% actualRRDistinctSuffixPointCore)
        C σ hSmooth P A hConnected N CN ss p hp)
      let ηT := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN CN η ss hs
      let z' := complexPointGeometricInsertion C σ p NN hNN (z ⊗ₜ[ℂ] v)
      have h := ih hs z'
      have hn := pointDownNorm_isometry C σ p NN hNN ηT.val κ ηT.property.1
        (coreNorm_smul _) (ActualDoubleDownNorm.coreNorm_pos _) z v
      change ηT.val z' = _ at hn
      have hg := actualRRSuffixGreenAbsolute C σ hSmooth P A hConnected N CN ss p hp v
      rw [actualRRWeightedPointCoordinate_norm C σ p (c p) (w p) (hw p)] at hg
      dsimp only at h ⊢
      rw [hn, hg] at h
      rw [actualRREvaluatedSuffixForm_cons, actualRRAdaptedSuffixBasis_vector_cons,
        actualRRSuffixInsertion_norm_cons C σ hSmooth N hN p ss η.val η.property.1,
        actualRRSuffixHeadBasis_fibre, actualRRUnitOrderedGreenFactor_cons]
      change η.val (actualRRSuffixInsertion C σ hSmooth N hN ss
        (z' ⊗ₜ[ℂ] topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss))) = _
      rw [h]
      ring

/-- Arbitrary quotient exterior vector, including each retained original
arithmetic frame. Only exterior linearity extends the same generator proof. -/
theorem actualRRSuffixInsertion_absolute
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (c : ∀ p : Pt, GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (w : Pt → ℝ) (hw : ∀ p, 0 < w p)
    (η : (pairedNorm% actualRRNormPacket) C σ N)
    (ss : List Pt) (hss : ss.Nodup)
    (z : pointLambda C σ (iteratedKernel f N ss))
    (u : TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0)) :
    let CN := fun p => geometricFibreWeightedHermitianCore N p.val (c p) (w p) (hw p)
    let L := fun p => actualRRWeightedPointCoordinate C σ p (c p) (w p)
    let down := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN CN η ss hss
    η.val (actualRRSuffixInsertion C σ hSmooth N hN ss (z ⊗ₜ[ℂ] u)) =
      down.val z * ‖actualRREvaluatedSuffixForm C σ hSmooth N hN L ss u‖ *
        actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss := by
  obtain ⟨a, rfl⟩ := topDetVector_spans (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss) u
  have h := actualRRSuffixInsertion_absolute_basis C σ hSmooth P A hConnected N hN c w hw η ss hss z
  simp only [TensorProduct.tmul_smul, map_smul, η.property.1, norm_smul]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using congrArg (fun t : ℝ => ‖a‖ * t) h

local macro "unitGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitRank%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitVolume%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-- Absolute UNIT retained-generator formula. The displayed factor is the
actual ambient unit canonical quotient determinant times V, not a bare
unit-dual isometry. There is only the already chosen unit determinant seed. -/
def actualRRUnitOriginalInsertion_absolute
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (ν0 : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ (c : ℂ) x, ν0 (c • x) = ‖c‖ * ν0 x)
    (hν0Pos : ∀ x, x ≠ 0 → 0 < ν0 x) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
  letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := (unitRank% originalSupportedUnitLine) C
  let hAU := locallyRankOne_twistDown E.ι U E.cartier hU
  let ss := primeHorizontalOrderedPoints C E σ
  let hss := (unitOrdered% primeHorizontalOrderedPoints_nodup) C E σ
  let η : (pairedNorm% actualRRNormPacket) C σ (complexLine C σ U) := ⟨ν0,hν0Hom,hν0Pos⟩
  let a := (unitGreen% actualRRUnitPointGreenDatum) C σ
  let down := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected
    (complexLine C σ U) (complexLine_locallyRankOne C σ U hU) (actualRRUnitGreenCore C σ) η ss hss
  let z := arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E U hU
    ((unitVolume% originalPointVolumeElement) C (twistDown E.ι U) hAU σ)
  let u := (actualRRFullSupportQuotientExterior C E σ U hU).symm
    (topDetVector (originalSupportedRetainedPointBasis C E U hU σ))
  show ‖σ (originalInsertionGenericRowScalar C E U hU)‖ *
      ν0 ((unitVolume% originalPointVolumeElement) C U hU σ) =
    down.val z * (‖σ (originalSupportedUnitBasisChangeScalar C E)‖ *
      actualRRRestrictionUnitFrameNorm C E σ) *
        actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss from by
    have h := actualRRSuffixInsertion_absolute C σ hSmooth P A hConnected
      (complexLine C σ U) (complexLine_locallyRankOne C σ U hU)
      (fun q => (a q).coordinate) (fun q => (a q).coefficient) (fun q => (a q).coefficient_pos)
      η ss hss z u
    have hg := arithmeticOriginalOrderedInsertion_retainedGenerator C σ E U hU hSmooth
    change actualRRSuffixInsertion C σ hSmooth (complexLine C σ U)
      (complexLine_locallyRankOne C σ U hU) ss (z ⊗ₜ[ℂ] u) = _ at hg
    have he := actualRRRetainedUnitSupportEvaluation C E σ hSmooth
    dsimp only at h
    rw [hg, η.property.1, he] at h
    exact h
end ArithCoh.Faltings.RiemannRochConstruction
