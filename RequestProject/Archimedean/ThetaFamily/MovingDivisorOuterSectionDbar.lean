import RequestProject.Archimedean.ThetaFamily.MovingDivisorOuterSection

/-!
# The outer logarithmic section differentiates to the original global form

On the chosen chart, the literal
outer coefficient gives the required derivative. The existing original
one-form descent law transports this equality to every frame. Off the cutoff
compact set the outer section is locally zero, and the supported global form
is zero. No global exactness premise is introduced.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric Filter TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.ThetaFamily

open ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance outerSectionDbarPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

variable (r : ℝ) (hr : 0 < r)
  (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
  (q : ℂ) (hq : ‖q‖ < r / 4)

/-- In the actual chosen frame, the derivative equals the original global
form, with the original sign and normalized logarithm. -/
theorem movingDivisorOuterSection_dbar_apply_self
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub) i).target}) :
    (complexFibreOpenLineDbar C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub)
      (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq)).val i z =
        (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq).val i
          ⟨z.val, z.property.1, mem_univ _⟩ := by
  rw [complexFibreOpenLineDbar_apply_of_representative C σ hSmooth O
    (movingDivisorOuterOpen C σ hSmooth p r hr hsub)
    (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq) i
    (movingDivisorOuterPotential r hr q) z.val
    (fun w => (movingDivisorOuterSection_apply_self C σ hSmooth p r hr hsub q hq w).symm)
    z.property]
  change form01 (localDbar (movingDivisorOuterPotential r hr q) z.val) =
    (supportedChartOneForm C σ hSmooth O i
      (movingDivisorSupportedCoefficient C σ hSmooth p r hr hsub q hq)).val i
        ⟨z.val, z.property.1, mem_univ _⟩
  rw [movingDivisorOuterPotential_localDbar C σ hSmooth p r hr hsub hq
    ((movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p r hr hsub z.property.1).mp
      z.property.2)]
  rw [supportedChartOneForm_apply_self C σ hSmooth O i
    (movingDivisorSupportedCoefficient C σ hSmooth p r hr hsub q hq)
    z.val z.property.1, movingDivisorSupportedCoefficient_apply]

/-- The actual outer section is locally zero off the cutoff compact set, so
its actual differential vanishes there in every receiving frame. -/
theorem movingDivisorOuterSection_dbar_zero_off_compact
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub) j).target})
    (hp : (φ j).symm z.val ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub)) :
    (complexFibreOpenLineDbar C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub)
      (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq)).val j z = 0 := by
  letI := complexRationalPoint_t2Space C σ
  let U := movingDivisorOuterOpen C σ hSmooth p r hr hsub
  let s := movingDivisorOuterSection C σ hSmooth p r hr hsub q hq
  let F := complexFibreOpenLineZeroRepresentative C σ hSmooth O U s j
  have hnbhd : ∀ᶠ x in 𝓝 ((φ j).symm z.val),
      x ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i
        (movingDivisorChartCutoff C σ hSmooth p r hr hsub) :=
    (complexFibreGlobalChartTestCompact_isCompact C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub)).isClosed.isOpen_compl.mem_nhds hp
  have hpull := ((φ j).continuousAt_symm z.property.1).eventually hnbhd
  have he : F =ᶠ[𝓝 z.val] (fun _ => 0) := by
    filter_upwards [(complexFibreOpenLineFrameChart C σ hSmooth O U j).open_target.mem_nhds
      z.property, hpull] with w hw hcw
    exact ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth O U s j).2
      ⟨w, hw⟩).trans
        (movingDivisorOuterSection_zero_off_compact C σ hSmooth p r hr hsub q hq j
          ⟨w, hw⟩ hcw)
  change localDbarForm F z.val = 0
  unfold localDbarForm
  rw [localDbar_eq_of_eventuallyEq he]
  simp only [localDbar, fderiv_const_apply, map_zero]
  ext v
  change (0 : ℂ) * star v = 0
  exact zero_mul _

/-- The original global form's support is contained in the physical compact
support of the original cutoff. -/
theorem movingDivisorGlobalForm_zero_off_cutoff
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O ⊤ j).target})
    (hp : (φ j).symm z.val ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub)) :
    (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq).val j z = 0 := by
  apply supportedChartOneForm_zero_off_compact C σ hSmooth O i
    (movingDivisorSupportedCoefficient C σ hSmooth p r hr hsub q hq) j z
  rintro ⟨w, hw, he⟩
  apply hp
  refine ⟨w, ?_, he⟩
  exact movingDivisorCutoffDbarSupport_subset_cutoff r hr
    (movingDivisorSupportedCoefficient_support C σ hSmooth p r hr hsub q hq hw)

/-- The actual differential of the constructed outer section is the actual
restriction of the already constructed global logarithmic form. -/
theorem movingDivisorOuterSection_dbar :
    complexFibreOpenLineDbar C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub)
      (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq) =
        complexFibreOpenLineOneRestrict C σ hSmooth O
          (show movingDivisorOuterOpen C σ hSmooth p r hr hsub ≤ ⊤ from le_top)
          (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq) := by
  let U := movingDivisorOuterOpen C σ hSmooth p r hr hsub
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth O U
  let β := complexFibreOpenLineDbar C σ hSmooth O U
    (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq)
  let α := complexFibreOpenLineOneRestrict C σ hSmooth O
    (show U ≤ ⊤ from le_top) (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq)
  change β = α
  apply Subtype.ext
  funext j z
  by_cases hp : (φ j).symm z.val ∈ complexFibreGlobalChartTestCompact C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub)
  · have hi : (φ j).symm z.val ∈ (φ i).source :=
      complexFibreGlobalChartTestCompact_subset C σ hSmooth O i
        (movingDivisorChartCutoff C σ hSmooth p r hr hsub) hp
    have hiz : (ψ j).symm z.val ∈ (ψ i).source := ⟨hi, z.property.2⟩
    have hji : z.val ∈ ((ψ j).symm.trans (ψ i)).source := ⟨z.property, hiz⟩
    have he : β.val i
        ⟨((ψ j).symm.trans (ψ i)) z.val, (ψ i).map_source hiz⟩ =
        α.val i ⟨((ψ j).symm.trans (ψ i)) z.val, (ψ i).map_source hiz⟩ :=
      movingDivisorOuterSection_dbar_apply_self C σ hSmooth p r hr hsub q hq
        ⟨((ψ j).symm.trans (ψ i)) z.val, (ψ i).map_source hiz⟩
    rw [β.property.2.2 j i z.val hji, α.property.2.2 j i z.val hji, he]
  · have hβ := movingDivisorOuterSection_dbar_zero_off_compact C σ hSmooth p
      r hr hsub q hq j z hp
    have hα := movingDivisorGlobalForm_zero_off_cutoff C σ hSmooth p r hr hsub q hq j
      ⟨z.val, z.property.1, mem_univ _⟩ hp
    exact hβ.trans hα.symm

end ArithCoh.Archimedean.ThetaFamily
