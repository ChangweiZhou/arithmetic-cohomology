import RequestProject.Archimedean.ThetaFamily.MovingDivisorInnerSection

/-!
# The original logarithmic overlap section and its two smooth potentials

The actual inner disk and actual
global outer complement cover the curve. On their intersection the genuine
normalized logarithm defines an original unit-line section, and it is exactly
the restricted outer potential minus the restricted inner potential. Both
potentials differentiate to the same constructed global form.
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

local instance logarithmicSectionsPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

variable (r : ℝ) (hr : 0 < r)
  (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)

/-- The original inner/outer two-open cover. -/
def movingDivisorPotentialCover : Bool → ComplexFibreAnalyticOpen C σ
  | false => movingDivisorInnerOpen C σ hSmooth p r hr hsub
  | true => movingDivisorOuterOpen C σ hSmooth p r hr hsub

theorem movingDivisorPotentialCover_top :
    (⊤ : ComplexFibreAnalyticOpen C σ) ≤
      iSup (movingDivisorPotentialCover C σ hSmooth p r hr hsub) := by
  intro x _
  apply Opens.mem_iSup.mpr
  by_cases hx : x ∈ movingDivisorInnerCompact C σ hSmooth p r
  · rcases hx with ⟨z, hz, rfl⟩
    have hzr : z ∈ ball (0 : ℂ) r := movingDivisorCutoff_half_closedBall_subset r hr hz
    have hzt : z ∈ (φ i).target :=
      (chosenMovingDisk C σ hSmooth p r hr hsub).subordinate hzr
    refine ⟨false, (φ i).map_target hzt, ?_⟩
    change (φ i) ((φ i).symm z) ∈ ball (0 : ℂ) r
    simpa only [(φ i).right_inv hzt] using hzr
  · exact ⟨true, hx⟩

/-- The overlap is on the actual curve, not an independently supplied annulus. -/
def movingDivisorLogOverlap : ComplexFibreAnalyticOpen C σ :=
  movingDivisorInnerOpen C σ hSmooth p r hr hsub ⊓
    movingDivisorOuterOpen C σ hSmooth p r hr hsub

theorem movingDivisorLogOverlap_target_subset_annulus :
    (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorLogOverlap C σ hSmooth p r hr hsub) i).target ⊆
      (chosenMovingDisk C σ hSmooth p r hr hsub).movingPointAnnulus C σ hSmooth := by
  intro z hz
  have hlower := (movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p r hr hsub hz.1).mp
    hz.2.2
  have hupper := movingDivisorInnerOpen_target_subset C σ hSmooth p r hr hsub
    (show z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub) i).target from ⟨hz.1, hz.2.1⟩)
  exact ⟨by simpa only [chosenMovingDisk, sub_zero] using hlower,
    by simpa only [chosenMovingDisk] using hupper⟩

variable (q : ℂ) (hq : ‖q‖ < r / 4)

/-- The genuine normalized logarithm as an original open unit-line section. -/
def movingDivisorLogSection :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O
      (movingDivisorLogOverlap C σ hSmooth p r hr hsub) :=
  complexFibreOpenLineZeroFromFrameOn C σ hSmooth O
    (movingDivisorLogOverlap C σ hSmooth p r hr hsub) i
    (fun _ hx => hx.1.1) (divisorLogCocycle q)
    ((((movingDivisorLogCocycle_analyticOnNhd C σ hSmooth p r hr hsub hq).mono
      (movingDivisorLogOverlap_target_subset_annulus C σ hSmooth p r hr hsub)).contDiffOn_of_completeSpace
        (n := ∞)).restrict_scalars ℝ)

/-- The positive logarithmic jump is an equality of the original restricted
unit-line sections, in every actual receiving frame. -/
theorem movingDivisorPotentials_coboundary :
    complexFibreOpenLineZeroRestrict C σ hSmooth O
      (show movingDivisorLogOverlap C σ hSmooth p r hr hsub ≤
        movingDivisorOuterOpen C σ hSmooth p r hr hsub from inf_le_right)
      (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq) -
    complexFibreOpenLineZeroRestrict C σ hSmooth O
      (show movingDivisorLogOverlap C σ hSmooth p r hr hsub ≤
        movingDivisorInnerOpen C σ hSmooth p r hr hsub from inf_le_left)
      (movingDivisorInnerSection C σ hSmooth p r hr hsub q hq) =
        movingDivisorLogSection C σ hSmooth p r hr hsub q hq := by
  apply Subtype.ext
  funext j z
  change (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq).val j
      ⟨z.val, z.property.1, z.property.2.2⟩ -
    (movingDivisorInnerSection C σ hSmooth p r hr hsub q hq).val j
      ⟨z.val, z.property.1, z.property.2.1⟩ = _
  rw [movingDivisorOuterSection_apply_of_mem C σ hSmooth p r hr hsub q hq j
    ⟨z.val, z.property.1, z.property.2.2⟩ z.property.2.1.1]
  change complexFibreLineFrameCoefficient C σ hSmooth O j i z.val *
      movingDivisorOuterPotential r hr q ((φ i) ((φ j).symm z.val)) -
    complexFibreLineFrameCoefficient C σ hSmooth O j i z.val *
      movingDivisorInnerPotential r hr q ((φ i) ((φ j).symm z.val)) =
    complexFibreLineFrameCoefficient C σ hSmooth O j i z.val *
      divisorLogCocycle q ((φ i) ((φ j).symm z.val))
  rw [← mul_sub, movingDivisorOuterPotential_sub_inner]

/-- The overlap logarithm is closed under the actual original differential,
because the two actual potentials differentiate to the same restricted form. -/
theorem movingDivisorLogSection_dbar :
    complexFibreOpenLineDbar C σ hSmooth O
      (movingDivisorLogOverlap C σ hSmooth p r hr hsub)
      (movingDivisorLogSection C σ hSmooth p r hr hsub q hq) = 0 := by
  rw [← movingDivisorPotentials_coboundary, map_sub, sub_eq_zero]
  have hout := LinearMap.congr_fun
    (complexFibreOpenLineDbar_restrict C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub)
      (show movingDivisorLogOverlap C σ hSmooth p r hr hsub ≤
        movingDivisorOuterOpen C σ hSmooth p r hr hsub from inf_le_right))
    (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq)
  have hin := LinearMap.congr_fun
    (complexFibreOpenLineDbar_restrict C σ hSmooth O
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub)
      (show movingDivisorLogOverlap C σ hSmooth p r hr hsub ≤
        movingDivisorInnerOpen C σ hSmooth p r hr hsub from inf_le_left))
    (movingDivisorInnerSection C σ hSmooth p r hr hsub q hq)
  dsimp only [LinearMap.comp_apply] at hout hin
  rw [movingDivisorOuterSection_dbar] at hout
  rw [movingDivisorInnerSection_dbar] at hin
  exact hout.symm.trans hin

theorem movingDivisorLogSection_holomorphic :
    ComplexFibreOpenLineZeroHolomorphic C σ hSmooth O
      (movingDivisorLogOverlap C σ hSmooth p r hr hsub)
      (movingDivisorLogSection C σ hSmooth p r hr hsub q hq) :=
  (complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth O _ _).mp
    (movingDivisorLogSection_dbar C σ hSmooth p r hr hsub q hq)

end ArithCoh.Archimedean.ThetaFamily
