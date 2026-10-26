import FaltingsRRActualHorizontalHeadGram
import FaltingsRRActualHorizontalHeadDownReadback
import FaltingsRRActualRetainedSupportEvaluation
import FaltingsRROriginalOrderedRetainedGenerator

/-! SOURCE ONLY / UNCOMPILED. Complete scalar-product application on the
actual signed power/tail packets. All maps, metrics, canonical frame changes
and the unit row are the existing original ones. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.TwistGeneration ArithCoh.SerreLambda
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "headLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headFiniteReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (headLines% actualRRPrime) C
local notation "Tail[" d "," ps "]" =>
  (headLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "Pow[" p "," s "," n "]" =>
  (headLines% actualRRPrimePower) C hregular hdim p s n

section Pointwise
variable (σ : K →+* ℂ)
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance : EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "φ" => baseHom (complexFibreMap C σ)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local macro "headGreenDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))


/-- Equality of the already constructed core and its stored datum. -/
theorem actualRRHorizontalHeadUpperCore_datum (p : Prime) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) (q : ComplexRationalPoint C σ) :
    let a := actualRRHorizontalHeadUpperGreenDatum C hregular hdim σ hSmooth P A hConnected
      p positive d ps n q
    actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
      p positive d ps n q = geometricFibreWeightedHermitianCore _ q.val
        a.coordinate a.coefficient a.coefficient_pos := by
  have extCore {V : Type*} [AddCommGroup V] [Module ℂ V]
      (u v : InnerProductSpace.Core ℂ V) (hi : u.inner = v.inner) : u = v := by
    cases u
    cases v
    congr 3
    exact hi
  apply extCore
  funext x y
  exact actualRRHorizontalHeadUpperCore_inner C hregular hdim σ hSmooth P A hConnected
    p positive d ps n q x y

variable
  (ν0 : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ (c : ℂ) x, ν0 (c • x) = ‖c‖ * ν0 x)
  (hν0Pos : ∀ x, x ≠ 0 → 0 < ν0 x)

/-- The requested actual scalar product, now proved by the literal paired
suffix insertion application. This is not a new compatibility premise.
Both original row scalars, both retained frame scalars, the unit denominator,
and the actual lower/upper determinant norms remain in the equality. -/
theorem actualRRHorizontalHeadScalarProduct_proof
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    actualRRHorizontalHeadScalarProduct C hregular hdim σ hSmooth P A hConnected
      ν0 hν0Hom hν0Pos p hp positive d ps n := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
  letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  let U := SheafOfModules.unit C.X.ringCatSheaf
  let hU := (headLines% actualRRUnit_locallyRankOne) C
  let hAN := locallyRankOne_twistDown E.ι N E.cartier hN
  let hAU := locallyRankOne_twistDown E.ι U E.cartier hU
  let ss := primeHorizontalOrderedPoints C E σ
  let hss := (headOrdered% primeHorizontalOrderedPoints_nodup) C E σ
  let aN := actualRRHorizontalHeadUpperGreenDatum C hregular hdim σ hSmooth P A hConnected
    p positive d ps n
  let aU := (headGreenDatum% actualRRUnitPointGreenDatum) C σ
  let ηB := actualRRHorizontalHeadUpperPacket C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n
  let ηU : (headNorm% actualRRNormPacket) C σ (complexLine C σ U) := ⟨ν0,hν0Hom,hν0Pos⟩
  let ηA := actualRRHorizontalHeadLowerPacket C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n
  let ηAU := actualRRHorizontalUnitLowerPacket C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp
  let vA := (headHaar% originalPointVolumeElement) C (twistDown E.ι N) hAN σ
  let vAU := (headHaar% originalPointVolumeElement) C (twistDown E.ι U) hAU σ
  let zN := arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E N hN vA
  let zU := arithmeticOriginalTwistDownOrderedPointLambdaEquiv C σ E U hU vAU
  let qN := (actualRRFullSupportQuotientExterior C E σ N hN).symm
    (topDetVector (originalSupportedRetainedPointBasis C E N hN σ))
  let qU := (actualRRFullSupportQuotientExterior C E σ U hU).symm
    (topDetVector (originalSupportedRetainedPointBasis C E U hU σ))
  have hpairs := actualRRPairedSuffixNorm C σ hSmooth P A hConnected
    (complexLine C σ N) (complexLine C σ U)
    (complexLine_locallyRankOne C σ N hN) (complexLine_locallyRankOne C σ U hU)
    (fun q => (aN q).coordinate) (fun q => (aN q).coefficient) (fun q => (aN q).coefficient_pos)
    (fun q => (aU q).coordinate) (fun q => (aU q).coefficient) (fun q => (aU q).coefficient_pos)
    ηB ηU ss hss zN zU qN qU
  have hgenN := arithmeticOriginalOrderedInsertion_retainedGenerator C σ E N hN hSmooth
  have hgenU := arithmeticOriginalOrderedInsertion_retainedGenerator C σ E U hU hSmooth
  change actualRRSuffixInsertion C σ hSmooth (complexLine C σ N)
    (complexLine_locallyRankOne C σ N hN) ss (zN ⊗ₜ[ℂ] qN) = _ at hgenN
  change actualRRSuffixInsertion C σ hSmooth (complexLine C σ U)
    (complexLine_locallyRankOne C σ U hU) ss (zU ⊗ₜ[ℂ] qU) = _ at hgenU
  have hevalN := actualRRRetainedSupportEvaluation C E σ hSmooth N hN
    (fun q => (aN q).coordinate) (fun q => (aN q).coefficient) (fun q => (aN q).coefficient_pos)
  have hevalU := actualRRRetainedUnitSupportEvaluation C E σ hSmooth
  have hframe := actualRRHorizontalHeadRestrictionFrameNorm_eq_det
    C hregular hdim σ hSmooth P A hConnected p hp positive d ps n
  rw [← hframe] at hevalN
  have hdownN := actualRRHorizontalHeadLowerPacket_down C hregular hdim σ hSmooth P A hConnected
    ν0 hν0Hom hν0Pos p hp positive d ps n vA
  have hcoreN : (fun q => geometricFibreWeightedHermitianCore (complexLine C σ N) q.val
      (aN q).coordinate (aN q).coefficient (aN q).coefficient_pos) =
      actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected p positive d ps n := by
    funext q
    exact (actualRRHorizontalHeadUpperCore_datum C hregular hdim σ hSmooth P A hConnected
      p positive d ps n q).symm
  have hcoreU : (fun q => geometricFibreWeightedHermitianCore (complexLine C σ U) q.val
      (aU q).coordinate (aU q).coefficient (aU q).coefficient_pos) = actualRRUnitGreenCore C σ := rfl
  dsimp only at hpairs
  rw [hgenN, hgenU, ηB.property.1, ηU.property.1, hevalN, hevalU,
    hcoreN, hcoreU, ← hdownN] at hpairs
  change ‖σ (originalInsertionGenericRowScalar C E N hN)‖ *
      ηB.val ((headHaar% originalPointVolumeElement) C N hN σ) * ηAU.val vAU *
      (‖σ (originalSupportedUnitBasisChangeScalar C E)‖ * actualRRRestrictionUnitFrameNorm C E σ) =
    ‖σ (originalInsertionGenericRowScalar C E U hU)‖ *
      ν0 ((headHaar% originalPointVolumeElement) C U hU σ) * ηA.val vA *
      (‖σ (originalSupportedBasisChangeScalar C E N hN)‖ *
        actualRRHorizontalHeadRestrictionFrameNorm C hregular hdim σ hSmooth P A hConnected
          p hp positive d ps n) at hpairs
  exact (by simpa only [actualRRHorizontalHeadScalarProduct, mul_assoc] using hpairs)
end Pointwise
end ArithCoh.Faltings.RiemannRochConstruction
