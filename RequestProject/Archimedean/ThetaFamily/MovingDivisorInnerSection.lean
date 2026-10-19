import RequestProject.Archimedean.ThetaFamily.MovingDivisorOuterSectionDbar
import RequestProject.Archimedean.ThetaFamily.AbelCharacterCocycle

/-!
# The actual inner logarithmic section

This is the narrow original
open-section adapter for the constructed smooth inner potential. Its actual
derivative is the restriction of the already constructed global form.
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

local instance innerSectionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

variable (r : ℝ) (hr : 0 < r)
  (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)

/-- The actual physical open disk, using the existing original disk-open API. -/
def movingDivisorInnerOpen : ComplexFibreAnalyticOpen C σ :=
  abelDiskOpen C σ hSmooth (chosenMovingDisk C σ hSmooth p r hr hsub)

theorem movingDivisorInnerOpen_target_subset :
    (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub) i).target ⊆ ball (0 : ℂ) r := by
  intro z hz
  have hball : (φ i) ((φ i).symm z) ∈ ball (0 : ℂ) r := hz.2.2
  simpa only [(φ i).right_inv hz.1] using hball

variable (q : ℂ) (hq : ‖q‖ < r / 4)

/-- The original smooth unit-line section with the literal inner coefficient. -/
def movingDivisorInnerSection :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub) :=
  complexFibreOpenLineZeroFromFrameOn C σ hSmooth O
    (movingDivisorInnerOpen C σ hSmooth p r hr hsub) i
    (fun _ hx => hx.1) (movingDivisorInnerPotential r hr q)
    ((movingDivisorInnerPotential_contDiffOn C σ hSmooth p r hr hsub hq).mono
      (movingDivisorInnerOpen_target_subset C σ hSmooth p r hr hsub))

theorem movingDivisorInnerSection_apply_self
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub) i).target}) :
    (movingDivisorInnerSection C σ hSmooth p r hr hsub q hq).val i z =
      movingDivisorInnerPotential r hr q z.val :=
  complexFibreOpenLineZeroFromFrameOn_self C σ hSmooth O
    (movingDivisorInnerOpen C σ hSmooth p r hr hsub) i (fun _ hx => hx.1)
    (movingDivisorInnerPotential r hr q)
    ((movingDivisorInnerPotential_contDiffOn C σ hSmooth p r hr hsub hq).mono
      (movingDivisorInnerOpen_target_subset C σ hSmooth p r hr hsub)) z

/-- The actual inner differential in its defining frame. -/
theorem movingDivisorInnerSection_dbar_apply_self
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub) i).target}) :
    (complexFibreOpenLineDbar C σ hSmooth O
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub)
      (movingDivisorInnerSection C σ hSmooth p r hr hsub q hq)).val i z =
        (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq).val i
          ⟨z.val, z.property.1, mem_univ _⟩ := by
  rw [complexFibreOpenLineDbar_apply_of_representative C σ hSmooth O
    (movingDivisorInnerOpen C σ hSmooth p r hr hsub)
    (movingDivisorInnerSection C σ hSmooth p r hr hsub q hq) i
    (movingDivisorInnerPotential r hr q) z.val
    (fun w => (movingDivisorInnerSection_apply_self C σ hSmooth p r hr hsub q hq w).symm)
    z.property]
  change form01 (localDbar (movingDivisorInnerPotential r hr q) z.val) =
    (supportedChartOneForm C σ hSmooth O i
      (movingDivisorSupportedCoefficient C σ hSmooth p r hr hsub q hq)).val i
        ⟨z.val, z.property.1, mem_univ _⟩
  rw [movingDivisorInnerPotential_localDbar C σ hSmooth p r hr hsub hq
    (movingDivisorInnerOpen_target_subset C σ hSmooth p r hr hsub z.property)]
  rw [supportedChartOneForm_apply_self C σ hSmooth O i
    (movingDivisorSupportedCoefficient C σ hSmooth p r hr hsub q hq)
    z.val z.property.1, movingDivisorSupportedCoefficient_apply]

/-- The inner differential equals the restriction of the actual global form
as an equality of original one-form sections, not just scalar coefficients. -/
theorem movingDivisorInnerSection_dbar :
    complexFibreOpenLineDbar C σ hSmooth O
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub)
      (movingDivisorInnerSection C σ hSmooth p r hr hsub q hq) =
        complexFibreOpenLineOneRestrict C σ hSmooth O
          (show movingDivisorInnerOpen C σ hSmooth p r hr hsub ≤ ⊤ from le_top)
          (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq) := by
  let U := movingDivisorInnerOpen C σ hSmooth p r hr hsub
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth O U
  let β := complexFibreOpenLineDbar C σ hSmooth O U
    (movingDivisorInnerSection C σ hSmooth p r hr hsub q hq)
  let α := complexFibreOpenLineOneRestrict C σ hSmooth O
    (show U ≤ ⊤ from le_top) (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq)
  change β = α
  apply Subtype.ext
  funext j z
  have hiz : (ψ j).symm z.val ∈ (ψ i).source := ⟨z.property.2.1, z.property.2⟩
  have hji : z.val ∈ ((ψ j).symm.trans (ψ i)).source := ⟨z.property, hiz⟩
  have he : β.val i
      ⟨((ψ j).symm.trans (ψ i)) z.val, (ψ i).map_source hiz⟩ =
      α.val i ⟨((ψ j).symm.trans (ψ i)) z.val, (ψ i).map_source hiz⟩ :=
    movingDivisorInnerSection_dbar_apply_self C σ hSmooth p r hr hsub q hq
      ⟨((ψ j).symm.trans (ψ i)) z.val, (ψ i).map_source hiz⟩
  rw [β.property.2.2 j i z.val hji, α.property.2.2 j i z.val hji, he]

end ArithCoh.Archimedean.ThetaFamily
