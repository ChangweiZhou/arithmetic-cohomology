import FaltingsRRActualSuffixGreenRatio
import Mathlib.Tactic.Ring

/-! SOURCE ONLY / UNCOMPILED. Numerical factor already present in the SAME
ordered suffix recursion. No new metric, order law, or cancellation theorem. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical
local macro "suffixNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local notation "f" => complexFibreMap C σ
local notation "Pt" => ComplexRationalPoint C σ

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper f := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 f :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace Pt := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Exactly the inverse off-support Green factors encountered in the original
ordered insertion, with the original list order left unchanged. -/
def actualRRUnitOrderedGreenFactor : List Pt → ℝ
  | [] => 1
  | p :: ss => ((ss.map (fun q =>
      complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p)).prod)⁻¹ *
        actualRRUnitOrderedGreenFactor ss

@[simp] theorem actualRRUnitOrderedGreenFactor_nil :
    actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected [] = 1 := rfl

@[simp] theorem actualRRUnitOrderedGreenFactor_cons (p : Pt) (ss : List Pt) :
    actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected (p :: ss) =
      ((ss.map (fun q => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p)).prod)⁻¹ *
        actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss := rfl

theorem actualRRSuffixGreenProduct_pos (ss : List Pt) (p : Pt) (hp : p ∉ ss) :
    0 < (ss.map (fun q => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p)).prod := by
  induction ss with
  | nil => exact zero_lt_one
  | cons q ss ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_pos (complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected q p
        (fun h => hp (List.mem_cons.mpr (Or.inl h))))
        (ih (fun h => hp (List.mem_cons_of_mem q h)))

theorem actualRRUnitOrderedGreenFactor_pos (ss : List Pt) (hs : ss.Nodup) :
    0 < actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss := by
  induction ss with
  | nil => exact zero_lt_one
  | cons p ss ih =>
      rw [actualRRUnitOrderedGreenFactor_cons]
      exact mul_pos (inv_pos.mpr (actualRRSuffixGreenProduct_pos C σ hSmooth P A hConnected
        ss p (List.nodup_cons.mp hs).1)) (ih (List.nodup_cons.mp hs).2)

/-- Absolute version of the SAME suffix fibre law. This just records the
inverse factors instead of cancelling them against a second coefficient line. -/
theorem actualRRSuffixGreenAbsolute
    (N : (complexFibre C σ).Modules)
    (cN : ∀ q : Pt, InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (ss : List Pt) (q : Pt) (hq : q ∉ ss)
    (x : GeometricComplexPointFibre (iteratedKernel f N ss) q.val) :
    coreNorm (FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore
        C σ hSmooth P A hConnected N cN ss q hq) x =
      coreNorm (cN q) (actualRRSuffixFibreInclusion C σ N ss q x) *
        ((ss.map (fun p => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q)).prod)⁻¹ := by
  induction ss with
  | nil =>
      rw [FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore.eq_1]
      erw [actualRRSuffixFibreInclusion_nil]
      simp only [List.map_nil, List.prod_nil, inv_one, mul_one]
  | cons p ss ih =>
      have ht : q ∉ ss := fun h => hq (List.mem_cons_of_mem p h)
      have h := ih ht (ActualCrossFibreCompatibility.fibreCrossMap C σ q p (iteratedKernel f N ss) x)
      rw [FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore.eq_2, ActualOffSupportFibreTensor.twistGreenCore_norm,
        actualRRSuffixFibreInclusion_cons, h]
      simp only [List.map_cons, List.prod_cons, mul_inv_rev]
      ring
end ArithCoh.Faltings.RiemannRochConstruction
