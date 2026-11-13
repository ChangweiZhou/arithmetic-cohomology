module

public import RequestProject.Archimedean.ComplexFibreLineOneFromFrame
public import RequestProject.Archimedean.ComplexFibreGlobalChartTests

/-!
# A global actual one-form from a compactly supported chart coefficient

The local line-valued (0,1)-form is constructed in the actual frame and glued
to zero on the complement of the actual physical compact support. Its
transport multiplier is the original line coefficient times the conjugate
coordinate derivative. The input is a compact test coefficient itself; no
global smooth primitive, or assertion that the coefficient is exact, occurs.

-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance supportedChartOneFormPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (i : ComplexFibreLineFrameChartIndex C σ L)
  (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))

/-- The actual local one-form with the prescribed compact test coefficient. -/
def supportedChartOneFormLocal :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L
      (complexFibreGlobalChartTestOpen C σ hSmooth L i) :=
  complexFibreOpenLineOneFromFrameOn C σ hSmooth L
    (complexFibreGlobalChartTestOpen C σ hSmooth L i) i
    (fun _ hp => hp) t t.contDiff.contDiffOn

/-- The local form vanishes wherever the physical point misses the compact
image of the input coefficient's support. -/
theorem supportedChartOneFormLocal_zero_off_compact
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibreGlobalChartTestOpen C σ hSmooth L i) j).target})
    (hz : (complexFibreLineFrameChart C σ hSmooth L j).symm z.val ∉
      complexFibreGlobalChartTestCompact C σ hSmooth L i t) :
    (supportedChartOneFormLocal C σ hSmooth L i t).val j z = 0 := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  have ht : t ((φ i) ((φ j).symm z.val)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact hz ⟨(φ i) ((φ j).symm z.val), hs, (φ i).left_inv z.property.2⟩
  change form01 (complexFibreFormFrameCoefficient C σ hSmooth L j i z.val *
    t ((φ i) ((φ j).symm z.val))) = 0
  rw [ht, mul_zero]
  ext v
  change (0 : ℂ) * star v = 0
  exact zero_mul _

/-- The complement of the physical compact support is a genuine open. -/
def supportedChartOneFormOutside : ComplexFibreAnalyticOpen C σ := by
  letI := complexRationalPoint_t2Space C σ
  exact ⟨(complexFibreGlobalChartTestCompact C σ hSmooth L i t)ᶜ,
    (complexFibreGlobalChartTestCompact_isCompact C σ hSmooth L i t).isClosed.isOpen_compl⟩

/-- The genuine chart and the complement of the compact support cover the fibre. -/
def supportedChartOneFormCover : Bool → ComplexFibreAnalyticOpen C σ
  | false => complexFibreGlobalChartTestOpen C σ hSmooth L i
  | true => supportedChartOneFormOutside C σ hSmooth L i t

theorem supportedChartOneFormCover_top :
    (⊤ : ComplexFibreAnalyticOpen C σ) ≤
      iSup (supportedChartOneFormCover C σ hSmooth L i t) := by
  classical
  intro p _
  apply Opens.mem_iSup.mpr
  by_cases hp : p ∈ complexFibreGlobalChartTestCompact C σ hSmooth L i t
  · exact ⟨false, complexFibreGlobalChartTestCompact_subset C σ hSmooth L i t hp⟩
  · exact ⟨true, hp⟩

/-- The actual local form and the zero form on the support complement. -/
def supportedChartOneFormSections : ∀ a : Bool,
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L
      (supportedChartOneFormCover C σ hSmooth L i t a)
  | false => supportedChartOneFormLocal C σ hSmooth L i t
  | true => 0

/-- Compatibility is proved from vanishing of the input coefficient; it is
not a supplied descent or extension hypothesis. -/
theorem supportedChartOneFormSections_compatible :
    TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineOnePresheaf C σ hSmooth L)
      (supportedChartOneFormCover C σ hSmooth L i t)
      (supportedChartOneFormSections C σ hSmooth L i t) := by
  intro a b
  cases a <;> cases b
  · rfl
  · apply Subtype.ext
    funext j z
    change (supportedChartOneFormLocal C σ hSmooth L i t).val j
      ⟨z.val, z.property.1, z.property.2.1⟩ = 0
    exact supportedChartOneFormLocal_zero_off_compact C σ hSmooth L i t j
      ⟨z.val, z.property.1, z.property.2.1⟩ z.property.2.2
  · apply Subtype.ext
    funext j z
    change 0 = (supportedChartOneFormLocal C σ hSmooth L i t).val j
      ⟨z.val, z.property.1, z.property.2.2⟩
    exact (supportedChartOneFormLocal_zero_off_compact C σ hSmooth L i t j
      ⟨z.val, z.property.1, z.property.2.2⟩ z.property.2.1).symm
  · rfl

/-- The genuine global smooth line-valued (0,1)-form obtained by actual sheaf
gluing. Its coefficient in the chosen frame is exactly the supplied test. -/
def supportedChartOneForm :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ :=
  complexFibreOpenLineOneRestrict C σ hSmooth L
    (supportedChartOneFormCover_top C σ hSmooth L i t)
    (complexFibreLineOneGlue C σ hSmooth L
      (supportedChartOneFormCover C σ hSmooth L i t)
      (supportedChartOneFormSections C σ hSmooth L i t)
      (supportedChartOneFormSections_compatible C σ hSmooth L i t))

/-- Pointwise recovery on either member of the actual gluing cover. -/
theorem supportedChartOneForm_apply_cover (a : Bool)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).target})
    (ha : z.val ∈ (complexFibreOpenLineFrameChart C σ hSmooth L
      (supportedChartOneFormCover C σ hSmooth L i t a) j).target) :
    (supportedChartOneForm C σ hSmooth L i t).val j z =
      (supportedChartOneFormSections C σ hSmooth L i t a).val j ⟨z.val, ha⟩ := by
  exact complexFibreLineValuesGlue_eq C σ hSmooth L
    (supportedChartOneFormCover C σ hSmooth L i t)
    (fun a => (supportedChartOneFormSections C σ hSmooth L i t a).val)
    (complexFibreLineOne_compatibleValues C σ hSmooth L
      (supportedChartOneFormCover C σ hSmooth L i t)
      (supportedChartOneFormSections C σ hSmooth L i t)
      (supportedChartOneFormSections_compatible C σ hSmooth L i t))
    a j ⟨z.val, complexFibreOpenLineFrameChart_target_mono C σ hSmooth L
      (supportedChartOneFormCover_top C σ hSmooth L i t) j z.property⟩ ha

/-- The coefficient transport on the chart uses the genuine line factor
and the conjugate derivative factor, as for every original one-form. -/
theorem supportedChartOneForm_apply_of_mem
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).target})
    (hp : (complexFibreLineFrameChart C σ hSmooth L j).symm z.val ∈
      (complexFibreLineFrameChart C σ hSmooth L i).source) :
    (supportedChartOneForm C σ hSmooth L i t).val j z =
      form01 (complexFibreFormFrameCoefficient C σ hSmooth L j i z.val *
        t ((complexFibreLineFrameChart C σ hSmooth L i)
          ((complexFibreLineFrameChart C σ hSmooth L j).symm z.val))) := by
  exact supportedChartOneForm_apply_cover C σ hSmooth L i t false j z
    ⟨z.property.1, hp⟩

/-- Every actual receiving-chart value is zero off the physical compact support. -/
theorem supportedChartOneForm_zero_off_compact
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).target})
    (hp : (complexFibreLineFrameChart C σ hSmooth L j).symm z.val ∉
      complexFibreGlobalChartTestCompact C σ hSmooth L i t) :
    (supportedChartOneForm C σ hSmooth L i t).val j z = 0 := by
  exact supportedChartOneForm_apply_cover C σ hSmooth L i t true j z
    ⟨z.property.1, hp⟩

/-- The selected actual frame has literally the prescribed form coefficient. -/
theorem supportedChartOneForm_apply_self (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    (supportedChartOneForm C σ hSmooth L i t).val i ⟨z, hz, mem_univ _⟩ =
      form01 (t z) := by
  rw [supportedChartOneForm_apply_of_mem C σ hSmooth L i t i
    ⟨z, hz, mem_univ _⟩ ((complexFibreLineFrameChart C σ hSmooth L i).map_target hz)]
  rw [complexFibreFormFrameCoefficient_self C σ hSmooth L i hz,
    (complexFibreLineFrameChart C σ hSmooth L i).right_inv hz, one_mul]

/-- Evaluation on `1` reads the input scalar, with no conjugation or sign change. -/
theorem supportedChartOneForm_coefficient_self (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    (supportedChartOneForm C σ hSmooth L i t).val i ⟨z, hz, mem_univ _⟩ 1 = t z := by
  rw [supportedChartOneForm_apply_self C σ hSmooth L i t z hz]
  change t z * star (1 : ℂ) = t z
  simp only [star_one, mul_one]

/-- The original zero-extended coefficient equals the test on the whole plane. -/
theorem supportedChartOneForm_originalCoefficient_self (z : ℂ) :
    complexFibreOriginalFormCoefficient C σ hSmooth L
      (supportedChartOneForm C σ hSmooth L i t) i z = t z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target
  · rw [complexFibreOriginalFormCoefficient, dif_pos hz,
      supportedChartOneForm_coefficient_self C σ hSmooth L i t z hz]
  · rw [complexFibreOriginalFormCoefficient, dif_neg hz]
    exact (image_eq_zero_of_notMem_tsupport (fun hs => hz (t.tsupport_subset hs))).symm

/-- The original scalar coefficient also vanishes off the same physical compact set. -/
theorem supportedChartOneForm_originalCoefficient_zero_off_compact
    (j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hp : (complexFibreLineFrameChart C σ hSmooth L j).symm z ∉
      complexFibreGlobalChartTestCompact C σ hSmooth L i t) :
    complexFibreOriginalFormCoefficient C σ hSmooth L
      (supportedChartOneForm C σ hSmooth L i t) j z = 0 := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target
  · rw [complexFibreOriginalFormCoefficient, dif_pos hz,
      supportedChartOneForm_zero_off_compact C σ hSmooth L i t j
        ⟨z, hz, mem_univ _⟩ hp]
    rfl
  · exact dif_neg hz

end ArithCoh.Archimedean.ThetaFamily
