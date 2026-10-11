module

public import RequestProject.Archimedean.ComplexFibreScalarUnitFormCore
public import RequestProject.Archimedean.ComplexFibreUnitScalarReconstruction

/-!
# Genuine scalar/unit-line smooth form equivalence and dbar commutation

The inverse reads an original unit-line form in the canonical unit frame on
each full global coordinate chart. Its inherited representatives and descent
prove a coherent smooth scalar form. Both inverse identities are derived from
the actual coefficient and coordinate laws. The resulting equivalence makes
the already defined global scalar and line Dolbeault maps commute literally.
No form norm, completion, closed generator or compatibility record is added.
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
local instance complexFibreScalarUnitFormEquivalencePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Reading in the genuine unit frames recovers a scalar form on every
full original global chart target. -/
def complexFibreUnitFormToScalarCore :
    complexFibreSmoothLineOneSubmodule C σ hSmooth O →ₗ[ℂ]
      complexFibreCoherentSmooth01Submodule C σ hSmooth where
  toFun form := ⟨fun p z => form.val (complexFibreCanonicalUnitFrameChart C σ p)
      ⟨z.val, ⟨z.property, by trivial⟩⟩, by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      obtain ⟨F, hF, hFform⟩ := form.property.1 (complexFibreCanonicalUnitFrameChart C σ p)
      exact ⟨F, hF.mono (fun _ hz => ⟨hz, by trivial⟩),
        fun z => hFform ⟨z.val, ⟨z.property, by trivial⟩⟩⟩
    · intro p z a v
      exact form.property.2.1 (complexFibreCanonicalUnitFrameChart C σ p)
        ⟨z.val, ⟨z.property, by trivial⟩⟩ a v
    · intro p q z hz
      have hz' : z ∈ ((complexFibreLineFrameChart C σ hSmooth O
          (complexFibreCanonicalUnitFrameChart C σ p)).symm.trans
          (complexFibreLineFrameChart C σ hSmooth O
            (complexFibreCanonicalUnitFrameChart C σ q))).source :=
        ⟨⟨hz.1, by trivial⟩, ⟨hz.2, by trivial⟩⟩
      have hform := form.property.2.2 (complexFibreCanonicalUnitFrameChart C σ p)
        (complexFibreCanonicalUnitFrameChart C σ q) z hz'
      rw [complexFibreCanonicalUnitFrame_transition_coefficient C σ hSmooth p q z hz',
        one_smul] at hform
      exact hform⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem complexFibreUnitFormToScalarCore_apply
    (form : complexFibreSmoothLineOneSubmodule C σ hSmooth O)
    (p : ComplexRationalPoint C σ) (z : ℂ)
    (hz : z ∈ (complexFibreGlobalChartAt C σ hSmooth p).target) :
    (complexFibreUnitFormToScalarCore C σ hSmooth form).val p ⟨z, hz⟩ =
      form.val (complexFibreCanonicalUnitFrameChart C σ p) ⟨z, ⟨hz, by trivial⟩⟩ := rfl

theorem complexFibreUnitFormToScalarCore_leftInverse :
    Function.LeftInverse (complexFibreUnitFormToScalarCore C σ hSmooth)
      (complexFibreScalarFormToUnitCore C σ hSmooth) := by
  intro form
  apply Subtype.ext
  funext p z
  change complexFibreCanonicalUnitCoefficient C σ hSmooth
      (complexFibreCanonicalUnitFrameChart C σ p) z.val • form.val p z = form.val p z
  rw [complexFibreCanonicalUnitCoefficient_unitFrame C σ hSmooth p z.val
    ⟨z.property, by trivial⟩, one_smul]

theorem complexFibreUnitFormToScalarCore_rightInverse :
    Function.RightInverse (complexFibreUnitFormToScalarCore C σ hSmooth)
      (complexFibreScalarFormToUnitCore C σ hSmooth) := by
  intro form
  apply Subtype.ext
  funext i z
  let φ := complexFibreLineFrameChart C σ hSmooth O
  let j := complexFibreCanonicalUnitFrameChart C σ i.center
  let T := (φ i).symm.trans (φ j)
  have hz : z.val ∈ T.source :=
    complexFibreCanonicalUnitCoefficient_domain C σ hSmooth i z.val z.property
  have hform := form.property.2.2 i j z.val hz
  change form.val i z = complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val •
    (form.val j ⟨T z.val, (φ j).map_source hz.2⟩).comp (fderiv ℝ T z.val) at hform
  have harg : (⟨T z.val, (φ j).map_source hz.2⟩ : {w : ℂ // w ∈ (φ j).target}) =
      ⟨z.val, ⟨z.property.1, by trivial⟩⟩ := by
    apply Subtype.ext
    exact (φ i).right_inv z.property
  have hD : fderiv ℝ T z.val = ContinuousLinearMap.id ℝ ℂ :=
    complexFibreCanonicalUnitTransition_fderiv C σ hSmooth i z.val z.property
  rw [hD, ContinuousLinearMap.comp_id, harg] at hform
  exact hform.symm

/-- The original coherent scalar and smooth unit-line (0,1)-form spaces are
complex-linearly equivalent by the actual canonical unit. -/
def complexFibreScalarUnitFormCoreEquiv :
    complexFibreCoherentSmooth01Submodule C σ hSmooth ≃ₗ[ℂ]
      complexFibreSmoothLineOneSubmodule C σ hSmooth O :=
  LinearEquiv.ofLinear (complexFibreScalarFormToUnitCore C σ hSmooth)
    (complexFibreUnitFormToScalarCore C σ hSmooth)
    (LinearMap.ext (fun form => complexFibreUnitFormToScalarCore_rightInverse C σ hSmooth form))
    (LinearMap.ext (fun form => complexFibreUnitFormToScalarCore_leftInverse C σ hSmooth form))

/-- The already constructed literal scalar and line differentials commute
with multiplication by the genuine unit on their original smooth domains. -/
theorem complexFibreScalarUnitFormCore_dbar :
    (complexFibreScalarFormToUnitCore C σ hSmooth).comp
        (complexFibreGlobalScalarDbar C σ hSmooth) =
      (complexFibreGlobalLineDbar C σ hSmooth O).comp
        (complexFibreScalarToUnitCore C σ hSmooth) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext i z
  exact (complexFibreScalarToUnitCore_dbar C σ hSmooth f i z.val z.property).symm

/-- The same commuting square, stated with both genuine core equivalences. -/
theorem complexFibreScalarUnitFormCoreEquiv_dbar :
    (complexFibreScalarUnitFormCoreEquiv C σ hSmooth).toLinearMap.comp
        (complexFibreGlobalScalarDbar C σ hSmooth) =
      (complexFibreGlobalLineDbar C σ hSmooth O).comp
        (complexFibreScalarUnitCoreEquiv C σ hSmooth).toLinearMap :=
  complexFibreScalarUnitFormCore_dbar C σ hSmooth

end ArithCoh.Archimedean
