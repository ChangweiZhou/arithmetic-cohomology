import RequestProject.Archimedean.ThetaFamily.MovingDivisorOuterOpen
import RequestProject.Archimedean.ComplexFibreLineL2SmoothReconstruction

/-!
# The actual outer logarithmic section

The literal coefficient `rho * c`
defines an original smooth unit-line section on the outer part of the chosen
chart. It is glued to zero off the physical compact support of `rho`, using
the existing original degree-zero sheaf. No global logarithm or global
smoothness of the logarithmic coefficient is assumed.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.ThetaFamily

open ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance outerSectionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

variable (r : ℝ) (hr : 0 < r)
  (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
  (q : ℂ) (hq : ‖q‖ < r / 4)

/-- The actual local section, constructed by the existing original frame API
which asks for smoothness only on its receiving open. -/
def movingDivisorOuterLocal :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O
      (movingDivisorOuterCover C σ hSmooth p r hr hsub false) :=
  complexFibreOpenLineZeroFromFrameOn C σ hSmooth O
    (movingDivisorOuterCover C σ hSmooth p r hr hsub false) i
    (fun _ hx => hx.2) (movingDivisorOuterPotential r hr q) (by
      intro z hz
      exact (movingDivisorOuterPotential_contDiffAt C σ hSmooth p r hr hsub hq
        ((movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p r hr hsub hz.1).mp
          hz.2.1)).contDiffWithinAt)

/-- Local vanishing on the gluing overlap follows from the original cutoff's
support, without claiming compact support in the annulus. -/
theorem movingDivisorOuterLocal_zero_off_compact
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorOuterCover C σ hSmooth p r hr hsub false) j).target})
    (hz : (φ j).symm z.val ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub)) :
    (movingDivisorOuterLocal C σ hSmooth p r hr hsub q hq).val j z = 0 := by
  have ht : movingDivisorCutoff r hr ((φ i) ((φ j).symm z.val)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact hz ⟨(φ i) ((φ j).symm z.val), hs, (φ i).left_inv z.property.2.2⟩
  change complexFibreLineFrameCoefficient C σ hSmooth O j i z.val *
    (movingDivisorCutoff r hr ((φ i) ((φ j).symm z.val)) *
      divisorLogCocycle q ((φ i) ((φ j).symm z.val))) = 0
  rw [ht, zero_mul, mul_zero]

/-- The outer chart potential and the zero section on the cutoff complement. -/
def movingDivisorOuterSections : ∀ a : Bool,
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O
      (movingDivisorOuterCover C σ hSmooth p r hr hsub a)
  | false => movingDivisorOuterLocal C σ hSmooth p r hr hsub q hq
  | true => 0

theorem movingDivisorOuterSections_compatible :
    TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineZeroPresheaf C σ hSmooth O)
      (movingDivisorOuterCover C σ hSmooth p r hr hsub)
      (movingDivisorOuterSections C σ hSmooth p r hr hsub q hq) := by
  intro a b
  cases a <;> cases b
  · rfl
  · apply Subtype.ext
    funext j z
    change (movingDivisorOuterLocal C σ hSmooth p r hr hsub q hq).val j
      ⟨z.val, z.property.1, z.property.2.1⟩ = 0
    exact movingDivisorOuterLocal_zero_off_compact C σ hSmooth p r hr hsub q hq j
      ⟨z.val, z.property.1, z.property.2.1⟩ z.property.2.2.2
  · apply Subtype.ext
    funext j z
    change 0 = (movingDivisorOuterLocal C σ hSmooth p r hr hsub q hq).val j
      ⟨z.val, z.property.1, z.property.2.2⟩
    exact (movingDivisorOuterLocal_zero_off_compact C σ hSmooth p r hr hsub q hq j
      ⟨z.val, z.property.1, z.property.2.2⟩ z.property.2.1.2).symm
  · rfl

/-- The outer potential as a genuine smooth section on the original global
complement of the physical closed half-radius disk. -/
def movingDivisorOuterSection :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub) :=
  complexFibreOpenLineZeroRestrict C σ hSmooth O
    (movingDivisorOuterCover_covers C σ hSmooth p r hr hsub)
    (complexFibreLineZeroGlue C σ hSmooth O
      (movingDivisorOuterCover C σ hSmooth p r hr hsub)
      (movingDivisorOuterSections C σ hSmooth p r hr hsub q hq)
      (movingDivisorOuterSections_compatible C σ hSmooth p r hr hsub q hq))

/-- Pointwise recovery on either member of the actual outer gluing cover. -/
theorem movingDivisorOuterSection_apply_cover (a : Bool)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub) j).target})
    (ha : z.val ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorOuterCover C σ hSmooth p r hr hsub a) j).target) :
    (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq).val j z =
      (movingDivisorOuterSections C σ hSmooth p r hr hsub q hq a).val j ⟨z.val, ha⟩ := by
  exact complexFibreLineValuesGlue_eq C σ hSmooth O
    (movingDivisorOuterCover C σ hSmooth p r hr hsub)
    (fun a => (movingDivisorOuterSections C σ hSmooth p r hr hsub q hq a).val)
    (complexFibreLineZero_compatibleValues C σ hSmooth O
      (movingDivisorOuterCover C σ hSmooth p r hr hsub)
      (movingDivisorOuterSections C σ hSmooth p r hr hsub q hq)
      (movingDivisorOuterSections_compatible C σ hSmooth p r hr hsub q hq))
    a j ⟨z.val, complexFibreOpenLineFrameChart_target_mono C σ hSmooth O
      (movingDivisorOuterCover_covers C σ hSmooth p r hr hsub) j z.property⟩ ha

/-- Literal original frame transport on the outer part of the chosen chart. -/
theorem movingDivisorOuterSection_apply_of_mem
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub) j).target})
    (hp : (φ j).symm z.val ∈ (φ i).source) :
    (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq).val j z =
      complexFibreLineFrameCoefficient C σ hSmooth O j i z.val *
        movingDivisorOuterPotential r hr q ((φ i) ((φ j).symm z.val)) := by
  exact movingDivisorOuterSection_apply_cover C σ hSmooth p r hr hsub q hq false j z
    ⟨z.property.1, z.property.2, hp⟩

/-- The section is literally zero wherever the original cutoff cannot be
nonzero, including outside the original chart. -/
theorem movingDivisorOuterSection_zero_off_compact
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub) j).target})
    (hp : (φ j).symm z.val ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i
      (movingDivisorChartCutoff C σ hSmooth p r hr hsub)) :
    (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq).val j z = 0 := by
  exact movingDivisorOuterSection_apply_cover C σ hSmooth p r hr hsub q hq true j z
    ⟨z.property.1, z.property.2, hp⟩

/-- The selected actual unit frame has precisely the literal outer coefficient. -/
theorem movingDivisorOuterSection_apply_self
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub) i).target}) :
    (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq).val i z =
      movingDivisorOuterPotential r hr q z.val := by
  rw [movingDivisorOuterSection_apply_of_mem C σ hSmooth p r hr hsub q hq i z
    ((φ i).map_target z.property.1)]
  rw [complexFibreLineFrameCoefficient_self C σ hSmooth O i z.val z.property.1,
    (φ i).right_inv z.property.1, one_mul]

/-- On the actual overlap with the inner disk, the original outer section
minus the already constructed inner potential is the genuine log cocycle. -/
theorem movingDivisorOuterSection_sub_inner (z : ℂ)
    (hzlower : r / 2 < ‖z‖) (hzupper : ‖z‖ < r) :
    ∃ hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
        (movingDivisorOuterOpen C σ hSmooth p r hr hsub) i).target,
      (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq).val i ⟨z, hz⟩ -
        movingDivisorInnerPotential r hr q z = divisorLogCocycle q z := by
  have hzt : z ∈ (φ i).target :=
    (chosenMovingDisk C σ hSmooth p r hr hsub).subordinate
      (by simpa only [chosenMovingDisk, mem_ball, dist_zero_right] using hzupper)
  have hzout := (movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p r hr hsub hzt).mpr hzlower
  refine ⟨⟨hzt, hzout⟩, ?_⟩
  rw [movingDivisorOuterSection_apply_self]
  exact movingDivisorOuterPotential_sub_inner r hr q z

end ArithCoh.Archimedean.ThetaFamily
