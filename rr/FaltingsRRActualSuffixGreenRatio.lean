import FaltingsRRActualFiniteSignedNorm
import FaltingsRROriginalSupportFiltrationEvaluation
import Mathlib.Tactic.Ring

/-! SOURCE ONLY / UNCOMPILED. Literal application of the existing off-support
Green law to the SAME finite06 suffix. This cross-multiplied formula cancels
its common Green factor between two coefficient lines. It neither changes
point order nor defines a new norm or a new Green normalization. -/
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

@[simp] theorem actualRRSuffixFibreInclusion_nil
    (N : (complexFibre C σ).Modules) (q : Pt)
    (x : GeometricComplexPointFibre N q.val) :
    actualRRSuffixFibreInclusion C σ N [] q x = x := by
  simp only [actualRRSuffixFibreInclusion, iteratedInclusion_nil,
    Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply]

/-- No tensor-coordinate comparison is involved: this is just functoriality
of the ORIGINAL composite inclusion, evaluated on the SAME point fibre. -/
@[simp] theorem actualRRSuffixFibreInclusion_cons
    (N : (complexFibre C σ).Modules) (p : Pt) (ss : List Pt) (q : Pt)
    (x : GeometricComplexPointFibre (iteratedKernel f N (p :: ss)) q.val) :
    actualRRSuffixFibreInclusion C σ N (p :: ss) q x =
      actualRRSuffixFibreInclusion C σ N ss q
        (ActualCrossFibreCompatibility.fibreCrossMap C σ q p
          (iteratedKernel f N ss) x) := by
  simp only [actualRRSuffixFibreInclusion, iteratedInclusion_cons,
    ActualCrossFibreCompatibility.fibreCrossMap, Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper f := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 f :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace Pt := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The common off-support Green factors cancel directly. In the horizontal
head application M is the unit line, N is the actual power/tail head, and the
cores are their existing finite06 cores. No independent metric equality is
an input. The proof is only repeated use of `twistGreenCore_norm`. -/
theorem actualRRSuffixGreenRatio
    (N M : (complexFibre C σ).Modules)
    (cN : ∀ q : Pt, InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (cM : ∀ q : Pt, InnerProductSpace.Core ℂ (GeometricComplexPointFibre M q.val))
    (ss : List Pt) (q : Pt) (hq : q ∉ ss)
    (x : GeometricComplexPointFibre (iteratedKernel f N ss) q.val)
    (y : GeometricComplexPointFibre (iteratedKernel f M ss) q.val) :
    coreNorm ((suffixNorm% actualRRDistinctSuffixPointCore)
        C σ hSmooth P A hConnected N cN ss q hq) x *
      coreNorm (cM q) (actualRRSuffixFibreInclusion C σ M ss q y) =
    coreNorm ((suffixNorm% actualRRDistinctSuffixPointCore)
        C σ hSmooth P A hConnected M cM ss q hq) y *
      coreNorm (cN q) (actualRRSuffixFibreInclusion C σ N ss q x) := by
  induction ss with
  | nil =>
      simp only [suffixNorm% actualRRDistinctSuffixPointCore,
        actualRRSuffixFibreInclusion_nil]
      exact mul_comm _ _
  | cons p ps ih =>
      have htail : q ∉ ps := fun h => hq (List.mem_cons_of_mem p h)
      let x' := ActualCrossFibreCompatibility.fibreCrossMap C σ q p
        (iteratedKernel f N ps) x
      let y' := ActualCrossFibreCompatibility.fibreCrossMap C σ q p
        (iteratedKernel f M ps) y
      have h := ih htail x' y'
      simp only [suffixNorm% actualRRDistinctSuffixPointCore,
        ActualOffSupportFibreTensor.twistGreenCore_norm,
        actualRRSuffixFibreInclusion_cons]
      simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        congrArg (fun z : ℝ =>
          z / complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q) h

end ArithCoh.Faltings.RiemannRochConstruction
