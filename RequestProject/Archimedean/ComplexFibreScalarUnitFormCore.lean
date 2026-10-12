module

public import RequestProject.Archimedean.ComplexFibreScalarUnitCore

/-!
# Actual coherent scalar (0,1)-forms in the canonical unit-line core

Multiplication by the genuine unit coefficient maps each original coherent
scalar form, restricted from the full global chart, into the original smooth
line-one descent space. Smoothness, anti-linearity and weighted pullback descent
are proved. The unit charts retain the full original coordinate targets; their
same-center transition has the actual identity derivative on that target.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarUnitFormCorePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A canonical unit frame restricts no points from the actual global chart. -/
theorem complexFibreCanonicalUnitFrameChart_target
    (p : ComplexRationalPoint C σ) :
    (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ p)).target =
        (complexFibreGlobalChartAt C σ hSmooth p).target := by
  ext z
  constructor
  · intro hz
    exact hz.1
  · intro hz
    exact ⟨hz, by trivial⟩

/-- Transitions between two occurrences of the same genuine global unit
have scalar frame coefficient one on the actual overlap. -/
theorem complexFibreCanonicalUnitFrame_transition_coefficient
    (p q : ComplexRationalPoint C σ) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ p)).symm.trans
        (complexFibreLineFrameChart C σ hSmooth O
          (complexFibreCanonicalUnitFrameChart C σ q))).source) :
    complexFibreLineFrameCoefficient C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ p)
      (complexFibreCanonicalUnitFrameChart C σ q) z = 1 := by
  rw [complexFibreLineFrameCoefficient_eq_at C σ hSmooth O _ _ z hz]
  exact complexLineTransitionAt_self C σ (complexFibreCanonicalUnitFrame C σ) _ _

/-- Switching to the canonical unit at the same chart center does not
change the coordinate function or its real differential. -/
theorem complexFibreCanonicalUnitTransition_fderiv
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    fderiv ℝ ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O
        (complexFibreCanonicalUnitFrameChart C σ i.center))) z =
          ContinuousLinearMap.id ℝ ℂ := by
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  have heq : ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O
        (complexFibreCanonicalUnitFrameChart C σ i.center)) : ℂ → ℂ) =ᶠ[𝓝 z] id := by
    filter_upwards [φ.open_target.mem_nhds hz] with w hw
    exact φ.right_inv hw
  exact (heq.fderiv_eq (𝕜 := ℝ)).trans fderiv_id

/-- The genuine unit multiplies a scalar form in every original frame,
with its tangent map retained rather than replaced by an abstract coefficient. -/
def complexFibreScalarFormToUnitCore :
    complexFibreCoherentSmooth01Submodule C σ hSmooth →ₗ[ℂ]
      complexFibreSmoothLineOneSubmodule C σ hSmooth O where
  toFun form := ⟨fun i z => complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val •
      form.val i.center ⟨z.val, z.property.1⟩, by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨F, hF, hFform⟩ := form.property.1 i.center
      refine ⟨fun z => complexFibreCanonicalUnitCoefficient C σ hSmooth i z • F z, ?_, ?_⟩
      · have hAn := complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i
        have hu := (hAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
        exact hu.smul (hF.mono (fun _ hz => hz.1))
      · intro z
        change complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val • F z.val =
          complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val •
            form.val i.center ⟨z.val, z.property.1⟩
        exact congrArg (fun V : ℂ →L[ℝ] ℂ =>
          complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val • V)
          (hFform ⟨z.val, z.property.1⟩)
    · intro i z a v
      change complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val *
          form.val i.center ⟨z.val, z.property.1⟩ (a * v) =
        star a * (complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val *
          form.val i.center ⟨z.val, z.property.1⟩ v)
      rw [form.property.2.1 i.center ⟨z.val, z.property.1⟩ a v]
      exact mul_left_comm _ _ _
    · intro i j z hz
      let φ := complexFibreLineFrameChart C σ hSmooth O
      let T := (φ i).symm.trans (φ j)
      have hform := form.property.2.2 i.center j.center z
        (complexFibreLineFrameChart_transition_source_subset C σ hSmooth O i j hz)
      change form.val i.center ⟨z, hz.1.1⟩ =
        (form.val j.center ⟨T z, ((φ j).map_source hz.2).1⟩).comp (fderiv ℝ T z) at hform
      change complexFibreCanonicalUnitCoefficient C σ hSmooth i z •
          form.val i.center ⟨z, hz.1.1⟩ =
        complexFibreLineFrameCoefficient C σ hSmooth O i j z •
          (complexFibreCanonicalUnitCoefficient C σ hSmooth j (T z) •
            form.val j.center ⟨T z, ((φ j).map_source hz.2).1⟩).comp (fderiv ℝ T z)
      rw [hform, complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z hz]
      simp only [ContinuousLinearMap.smul_comp, mul_smul]
      rfl
    ⟩
  map_add' form η := by
    apply Subtype.ext
    funext i z
    exact smul_add _ _ _
  map_smul' a form := by
    apply Subtype.ext
    funext i z
    change complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val •
        (a • form.val i.center ⟨z.val, z.property.1⟩) =
      a • (complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val •
        form.val i.center ⟨z.val, z.property.1⟩)
    exact smul_comm _ _ _

theorem complexFibreScalarFormToUnitCore_apply
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    (complexFibreScalarFormToUnitCore C σ hSmooth form).val i ⟨z, hz⟩ =
      complexFibreCanonicalUnitCoefficient C σ hSmooth i z •
        form.val i.center ⟨z, hz.1⟩ := rfl

end ArithCoh.Archimedean
