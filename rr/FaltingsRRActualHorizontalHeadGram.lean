import FaltingsRRActualHorizontalHeadHaar
import FaltingsRRActualSupportGramDeterminant

/-! Source-only literal use of the retained support Gram receiver. No tests. -/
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

/-- The stored coordinate/scaling datum of the existing head core. For a
positive step only the exact finite06 associator is composed into its coordinate. -/
def actualRRHorizontalHeadUpperGreenDatum (p : Prime) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) (q : ComplexRationalPoint C σ) :
    (headGreenDatum% ActualRRPointGreenDatum) C σ
      (actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n) q := by
  cases positive with
  | false =>
      exact (headGreenDatum% actualRRPrimePowerTailPointGreenDatum)
        C hregular hdim σ hSmooth P A hConnected p false n d ps q
  | true =>
      let Q := (headLines% actualRRPrimePositive) C hregular hdim p
      let R := Pow[p,true,n]
      let hQ := (headLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
      let hR := (headLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n
      let hT := (headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
      let J := tensorAssocLineIso Q R (Tail[d,ps]) hQ hR hT
      let e := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        ((Scheme.Modules.pullback q.val).mapIso ((PB).mapIso J.symm))).toLinearEquiv
      let a := (headGreenDatum% actualRRPrimePowerTailPointGreenDatum)
        C hregular hdim σ hSmooth P A hConnected p true (n+1) d ps q
      exact (headGreenDatum% ActualRRPointGreenDatum.mk) (e.trans ((headGreenDatum% ActualRRPointGreenDatum.coordinate) a))
        ((headGreenDatum% ActualRRPointGreenDatum.coefficient) a) ((headGreenDatum% ActualRRPointGreenDatum.coefficient_pos) a)

/-- Read the already defined core, with no isometry hypothesis. -/
theorem actualRRHorizontalHeadUpperCore_inner (p : Prime) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) (q : ComplexRationalPoint C σ)
    (x y : GeometricComplexPointFibre
      (complexLine C σ (actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n)) q.val) :
    let a := actualRRHorizontalHeadUpperGreenDatum C hregular hdim σ hSmooth P A hConnected
      p positive d ps n q
    (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
      p positive d ps n q).inner x y =
      inner ℂ (((headGreenDatum% ActualRRPointGreenDatum.coordinate) a) x / (((headGreenDatum% ActualRRPointGreenDatum.coefficient) a) : ℂ))
        (((headGreenDatum% ActualRRPointGreenDatum.coordinate) a) y / (((headGreenDatum% ActualRRPointGreenDatum.coefficient) a) : ℂ)) := by
  cases positive with
  | false => rfl
  | true =>
      dsimp only [actualRRHorizontalHeadUpperCore, actualRRHorizontalHeadUpperGreenDatum,
        actualRRPrimePowerTailPointCore, coreWeightedHermitian, weightedEquivalenceHermitianCore]
      simp only [Complex.ofReal_one, inv_one, one_smul]
      rfl

/-- Literal determinant readback on the intermediate head's retained canonical
frame. The only receiver data are the coordinate and positive coefficient
computed in finite06's same Green construction. -/
theorem actualRRHorizontalHeadRestrictionFrameNorm_eq_det
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
    letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
    letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
    let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
    let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
    let a := fun j => actualRRHorizontalHeadUpperGreenDatum C hregular hdim σ hSmooth P A hConnected
      p positive d ps n (primeHorizontalOriginalPoint C E σ j)
    actualRRHorizontalHeadRestrictionFrameNorm C hregular hdim σ hSmooth P A hConnected
      p hp positive d ps n =
      ‖(actualRRSupportFrameMetricMatrix C E σ N hN (fun j => ((headGreenDatum% ActualRRPointGreenDatum.coordinate) (a j)))
        (fun j => ((headGreenDatum% ActualRRPointGreenDatum.coefficient) (a j))) (fun j => ((headGreenDatum% ActualRRPointGreenDatum.coefficient_pos) (a j)))).det‖ := by
  intro E N hN a
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
  letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
  refine Eq.trans ?_ (actualRRSupportFrameCoordinateNorm_eq_det C E σ N hN _ _
    (fun j => (headGreenDatum% ActualRRPointGreenDatum.coefficient_pos) (a j)))
  unfold actualRRHorizontalHeadRestrictionFrameNorm actualRRSupportFrameCoordinateGram
  dsimp only
  refine congrArg (fun M : Matrix (Fin _) (Fin _) ℂ => Real.sqrt (Matrix.det M).re)
    (funext fun k => funext fun l => Finset.sum_congr rfl fun j _ => ?_)
  refine (actualRRHorizontalHeadUpperCore_inner C hregular hdim σ hSmooth P A hConnected
    p positive d ps n (primeHorizontalOriginalPoint C E σ j) _ _).trans ?_
  rw [RCLike.inner_apply', Complex.star_def]
  simp only [E, N, a]
  rfl

/-- Positivity of that SAME numerator frame norm, not a new norm premise. -/
theorem actualRRHorizontalHeadRestrictionFrameNorm_pos
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (n : ℕ) :
    0 < actualRRHorizontalHeadRestrictionFrameNorm C hregular hdim σ hSmooth P A hConnected
      p hp positive d ps n := by
  let E := (headLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (headLines% actualRRPrimeClosure_isIntegral) C p
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
  letI : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
  let N := actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps n
  let hN := actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps n
  let a := fun j => actualRRHorizontalHeadUpperGreenDatum C hregular hdim σ hSmooth P A hConnected
    p positive d ps n (primeHorizontalOriginalPoint C E σ j)
  have h := actualRRHorizontalHeadRestrictionFrameNorm_eq_det C hregular hdim σ hSmooth P A
    hConnected p hp positive d ps n
  simp only at h
  rw [h]
  exact norm_pos_iff.mpr (actualRRSupportFrameMetricMatrix_det_ne_zero C E σ N hN _ _
    (fun j => (headGreenDatum% ActualRRPointGreenDatum.coefficient_pos) (a j)))
end Pointwise
end ArithCoh.Faltings.RiemannRochConstruction
