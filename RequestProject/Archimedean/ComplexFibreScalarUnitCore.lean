module

public import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric
public import RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeault
public import RequestProject.Archimedean.ComplexFibreGlobalLineDbar

/-!
# Actual scalar smooth functions in the canonical unit-line smooth core

Multiplication by the genuine canonical unit identifies a global smooth
scalar function with its original line coefficients. The map is injective,
preserves the pointwise scalar metric, and intertwines the literal scalar
and line Dolbeault expressions, with their existing Wirtinger normalization.
No new scalar regularity predicate, metric witness, or operator equation is
postulated. Completion and equality of the closed generators remain separate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance : ChartedSpace ℂ (ComplexRationalPoint C σ) :=
  complexFibreChartedSpace C σ hSmooth

/-- The literal smooth coefficient of a scalar times the genuine unit. -/
def complexFibreScalarUnitRepresentative
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) : ℂ :=
  complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
    complexFibreScalarInChart C σ hSmooth f.val i.center z

theorem complexFibreScalarUnitRepresentative_smooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    ContDiffOn ℝ ∞ (complexFibreScalarUnitRepresentative C σ hSmooth f i)
      (complexFibreLineFrameChart C σ hSmooth O i).target := by
  have hAn := complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i
  have hu := (hAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  apply hu.mul
  intro z hz
  exact (complexFibreScalarInChart_contDiffAt C σ hSmooth f.val i.center z
    f.property hz.1).contDiffWithinAt

/-- Original global smooth scalars are mapped into the original smooth
unit-line descent space by their actual unit coefficients. -/
def complexFibreScalarToUnitCore :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℂ]
      complexFibreSmoothLineZeroSubmodule C σ hSmooth O where
  toFun f := ⟨fun i z => complexFibreScalarUnitRepresentative C σ hSmooth f i z.val, by
    refine ⟨?_, ?_⟩
    · intro i
      exact ⟨complexFibreScalarUnitRepresentative C σ hSmooth f i,
        complexFibreScalarUnitRepresentative_smooth C σ hSmooth f i, fun _ => rfl⟩
    · intro i j z hz
      let φ := complexFibreLineFrameChart C σ hSmooth O
      let p := (φ i).symm z
      have hpj : p ∈ (φ j).source := hz.2
      change complexFibreCanonicalUnitCoefficient C σ hSmooth i z * f.val p =
        complexFibreLineFrameCoefficient C σ hSmooth O i j z *
          (complexFibreCanonicalUnitCoefficient C σ hSmooth j ((φ j) p) *
            f.val ((φ j).symm ((φ j) p)))
      rw [(φ j).left_inv hpj,
        complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z hz]
      exact mul_assoc _ _ _⟩
  map_add' f g := by
    apply Subtype.ext
    funext i z
    exact mul_add _ _ _
  map_smul' a f := by
    apply Subtype.ext
    funext i z
    exact mul_left_comm _ _ _

theorem complexFibreScalarToUnitCore_apply
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    (complexFibreScalarToUnitCore C σ hSmooth f).val i ⟨z, hz⟩ =
      complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
        f.val ((complexFibreLineFrameChart C σ hSmooth O i).symm z) := rfl

/-- The canonical frame has unit coefficient one on its whole target. -/
theorem complexFibreCanonicalUnitCoefficient_unitFrame
    (p : ComplexRationalPoint C σ) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ p)).target) :
    complexFibreCanonicalUnitCoefficient C σ hSmooth
      (complexFibreCanonicalUnitFrameChart C σ p) z = 1 := by
  rw [complexFibreCanonicalUnitCoefficient_eq_at C σ hSmooth _ z hz]
  exact complexLineTransitionAt_self C σ (complexFibreCanonicalUnitFrame C σ) _ _

/-- Evaluation in the genuine global unit frame recovers the scalar. -/
theorem complexFibreScalarToUnitCore_unitFrame
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    let i := complexFibreCanonicalUnitFrameChart C σ p
    let φ := complexFibreLineFrameChart C σ hSmooth O i
    (complexFibreScalarToUnitCore C σ hSmooth f).val i
      ⟨φ p, φ.map_source (complexFibreLineFrameChart_mem_source C σ hSmooth O i)⟩ = f.val p := by
  dsimp only
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  have hp : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  rw [complexFibreScalarToUnitCore_apply C σ hSmooth f i (φ p) (φ.map_source hp),
    complexFibreCanonicalUnitCoefficient_unitFrame C σ hSmooth p _ (φ.map_source hp),
    one_mul, φ.left_inv hp]

theorem complexFibreScalarToUnitCore_injective :
    Function.Injective (complexFibreScalarToUnitCore C σ hSmooth) := by
  intro f g h
  apply Subtype.ext
  funext p
  have hv := congrArg (fun s =>
    let i := complexFibreCanonicalUnitFrameChart C σ p
    let φ := complexFibreLineFrameChart C σ hSmooth O i
    s.val i ⟨φ p, φ.map_source
      (complexFibreLineFrameChart_mem_source C σ hSmooth O i)⟩) h
  simpa only [complexFibreScalarToUnitCore_unitFrame] using hv

/-- The original canonical unit-line norm is exactly the scalar norm,
pointwise on every original frame target. -/
theorem complexFibreScalarToUnitCore_normSq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    (complexFibreCanonicalUnitMetric C σ hSmooth).weight i z *
      Complex.normSq ((complexFibreScalarToUnitCore C σ hSmooth f).val i ⟨z, hz⟩) =
        Complex.normSq (f.val ((complexFibreLineFrameChart C σ hSmooth O i).symm z)) := by
  rw [complexFibreScalarToUnitCore_apply, Complex.normSq_mul, ← mul_assoc]
  change complexFibreCanonicalUnitWeight C σ hSmooth i z *
    Complex.normSq (complexFibreCanonicalUnitCoefficient C σ hSmooth i z) * _ = _
  rw [complexFibreCanonicalUnitWeight_unit_norm C σ hSmooth i z hz, one_mul]

/-- The genuine scalar and line dbar expressions agree under the actual
canonical unit, retaining the original Wirtinger half-derivative convention. -/
theorem complexFibreScalarToUnitCore_dbar
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    (complexFibreGlobalLineDbar C σ hSmooth O
      (complexFibreScalarToUnitCore C σ hSmooth f)).val i ⟨z, hz⟩ =
        complexFibreCanonicalUnitCoefficient C σ hSmooth i z •
          complexFibreScalarDbarForm C σ hSmooth f.val i.center z := by
  rw [complexFibreGlobalLineDbar_apply_of_representative C σ hSmooth O
    (complexFibreScalarToUnitCore C σ hSmooth f) i
    (complexFibreScalarUnitRepresentative C σ hSmooth f i) z (fun _ => rfl) hz]
  have hu := (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i) z hz
  have hzero := localDbar_of_hasDerivAt hu.differentiableAt.hasDerivAt
  have hdiff : DifferentiableAt ℝ
      (complexFibreCanonicalUnitCoefficient C σ hSmooth i) z :=
    hu.differentiableAt.hasDerivAt.complexToReal_fderiv.differentiableAt
  have hf := (complexFibreScalarInChart_contDiffAt C σ hSmooth f.val i.center z
    f.property hz.1).differentiableAt (by simp)
  change localDbar (complexFibreScalarUnitRepresentative C σ hSmooth f i) z • dbarz =
    complexFibreCanonicalUnitCoefficient C σ hSmooth i z •
      (localDbar (complexFibreScalarInChart C σ hSmooth f.val i.center) z • dbarz)
  unfold complexFibreScalarUnitRepresentative
  rw [localDbar_mul hdiff hf, hzero, zero_mul, zero_add, mul_smul]

end ArithCoh.Archimedean
