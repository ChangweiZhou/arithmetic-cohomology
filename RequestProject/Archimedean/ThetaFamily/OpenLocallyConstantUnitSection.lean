module

public import RequestProject.Archimedean.ThetaFamily.LocallyConstantOpenAnalytic
public import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric
public import RequestProject.Archimedean.ComplexFibreHolomorphicLineSheaf

/-! Locally constant scalar functions on genuine analytic opens give actual
holomorphic unit-line sections, using the original canonical unit coefficients. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance openLocallyConstantUnitTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- The scalar function in the actual restricted frame chart. -/
def openScalarInFrame (U : ComplexFibreAnalyticOpen C σ) (u : U → ℂ)
    (i : ComplexFibreLineFrameChartIndex C σ O)
    (z : ↥(complexFibreOpenLineFrameChart C σ hSmooth O U i).target) : ℂ :=
  u ⟨(complexFibreLineFrameChart C σ hSmooth O i).symm z.val, z.property.2⟩

theorem openScalarInFrame_isLocallyConstant (U : ComplexFibreAnalyticOpen C σ)
    (u : U → ℂ) (hu : IsLocallyConstant u)
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    IsLocallyConstant (openScalarInFrame C σ hSmooth U u i) := by
  have hc : Continuous (fun z : ↥(complexFibreOpenLineFrameChart C σ hSmooth O U i).target =>
      (⟨(complexFibreLineFrameChart C σ hSmooth O i).symm z.val, z.property.2⟩ : U)) := by
    apply Continuous.subtype_mk
    exact ((complexFibreLineFrameChart C σ hSmooth O i).symm.continuousOn.mono
      (fun _ h => h.1)).restrict
  exact hu.comp_continuous hc

/-- A concrete ambient representative for the genuine unit-line coefficient. -/
def locallyConstantUnitRepresentative (U : ComplexFibreAnalyticOpen C σ) (u : U → ℂ)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) : ℂ :=
  complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
    openScalarExtension (complexFibreOpenLineFrameChart C σ hSmooth O U i).target
      (openScalarInFrame C σ hSmooth U u i) z

theorem locallyConstantUnitRepresentative_analytic (U : ComplexFibreAnalyticOpen C σ)
    (u : U → ℂ) (hu : IsLocallyConstant u)
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    AnalyticOnNhd ℂ (locallyConstantUnitRepresentative C σ hSmooth U u i)
      (complexFibreOpenLineFrameChart C σ hSmooth O U i).target :=
  ((complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i).mono
    (fun _ h => h.1)).mul
      (openScalarExtension_analyticOnNhd _
        (complexFibreOpenLineFrameChart C σ hSmooth O U i).open_target _
        (openScalarInFrame_isLocallyConstant C σ hSmooth U u hu i))

/-- Actual holomorphic scalar multiplication of the canonical algebraic unit. -/
def openLocallyConstantUnitSection (U : ComplexFibreAnalyticOpen C σ)
    (u : U → ℂ) (hu : IsLocallyConstant u) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O U := by
  let φ := complexFibreLineFrameChart C σ hSmooth O
  refine ⟨fun i z => complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val *
      u ⟨(φ i).symm z.val, z.property.2⟩, ?_, ?_⟩
  · intro i
    refine ⟨locallyConstantUnitRepresentative C σ hSmooth U u i, ?_, ?_⟩
    · intro z hz
      exact (((locallyConstantUnitRepresentative_analytic C σ hSmooth U u hu i) z hz).restrictScalars
        (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
    · intro z
      exact congrArg (fun a : ℂ => complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val * a)
        (openScalarExtension_apply _ (openScalarInFrame C σ hSmooth U u i) z)
  · intro i j z hz
    have hunit := complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z
      ⟨hz.1.1, hz.2.1⟩
    change complexFibreCanonicalUnitCoefficient C σ hSmooth i z * u _ =
      complexFibreLineFrameCoefficient C σ hSmooth O i j z *
        (complexFibreCanonicalUnitCoefficient C σ hSmooth j ((φ j) ((φ i).symm z)) * u _)
    rw [hunit]
    have he : (⟨(φ j).symm ((φ j) ((φ i).symm z)),
        (complexFibreOpenLineFrameChart C σ hSmooth O U j).map_source hz.2 |>.2⟩ : U) =
        ⟨(φ i).symm z, hz.1.2⟩ := Subtype.ext ((φ j).left_inv hz.2.1)
    exact (mul_assoc _ _ _).trans
      (congrArg (fun a : ℂ => complexFibreLineFrameCoefficient C σ hSmooth O i j z *
        (complexFibreCanonicalUnitCoefficient C σ hSmooth j ((φ j) ((φ i).symm z)) * a))
        (congrArg u he).symm)

@[simp] theorem openLocallyConstantUnitSection_apply (U : ComplexFibreAnalyticOpen C σ)
    (u : U → ℂ) (hu : IsLocallyConstant u)
    (i : ComplexFibreLineFrameChartIndex C σ O)
    (z : ↥(complexFibreOpenLineFrameChart C σ hSmooth O U i).target) :
    (openLocallyConstantUnitSection C σ hSmooth U u hu).val i z =
      complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val *
        u ⟨(complexFibreLineFrameChart C σ hSmooth O i).symm z.val, z.property.2⟩ := rfl

theorem openLocallyConstantUnitSection_dbar (U : ComplexFibreAnalyticOpen C σ)
    (u : U → ℂ) (hu : IsLocallyConstant u) :
    complexFibreOpenLineDbar C σ hSmooth O U
      (openLocallyConstantUnitSection C σ hSmooth U u hu) = 0 := by
  apply (complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth O U _).mpr
  intro i
  refine ⟨locallyConstantUnitRepresentative C σ hSmooth U u i,
    locallyConstantUnitRepresentative_analytic C σ hSmooth U u hu i, ?_⟩
  intro z
  exact congrArg (fun a : ℂ => complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val * a)
    (openScalarExtension_apply _ (openScalarInFrame C σ hSmooth U u i) z)

end ArithCoh.Archimedean.ThetaFamily
