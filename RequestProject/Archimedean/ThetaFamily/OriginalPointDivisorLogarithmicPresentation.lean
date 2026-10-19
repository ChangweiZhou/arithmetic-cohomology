import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorTransitionEvaluationFramed
import RequestProject.Archimedean.ThetaFamily.MovingDivisorLogarithmicSections
import RequestProject.Archimedean.ThetaFamily.MovingDivisorGlobalSerre

/-!
# An explicit logarithmic presentation of the original global divisor line

The physical inner disk is contained in the original global inner frame
open, and the physical outer open is contained pointwise in the original
algebraic support complement. The actual overlap points have the same
original scheme-valued lifts used to evaluate the divisor-line transition.

The presentation records those actual frames and their logarithmic jump,
the original smooth potential coboundary and common differential, and the
proved global Serre coordinate of that explicit differential. It does not
define a canonical line-to-cohomology map, establish choice independence,
or classify global Picard groups.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Opposite Set Metric TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance physicalPresentationPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "X" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.IdealSheafData.toModules
  (Scheme.Hom.ker (tensorDiagonal C σ hSmooth p))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O i
attribute [local instance] sliceSectionAlgebra

/-- An actual point of the physical inner disk is the original chosen-chart
point at its canonical-unit coordinate, which lies in the same radius disk. -/
theorem movingDivisorInnerOpen_originalCoordinate
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    {x : ComplexRationalPoint C σ}
    (hx : x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub) :
    (φ) x ∈ ball (0 : ℂ) r ∧
      originalChartPoint C σ hSmooth p ((φ) x) = x := by
  have hxsource : x ∈ (φ).source := hx.1
  have hxball : (φ) x ∈ ball (0 : ℂ) r := hx.2
  have he : (φ).symm ((φ) x) = originalChartPoint C σ hSmooth p ((φ) x) :=
    chosenMovingDisk_point_eq_originalChartPoint C σ hSmooth p r hr hsub ((φ) x)
  exact ⟨hxball, he.symm.trans ((φ).left_inv hxsource)⟩

/-- The physical overlap receiver constructs a genuine lift of the same
actual point. Its only inner-membership input is supplied by the uniform
frame producer; the annulus and outer membership are derived here. -/
theorem originalPointDivisor_physicalOverlap
    (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b))
    (τ : Γ(I, (X).basicOpen v)) (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
    (hι : (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (h0 : 0 ∈ (d).chart.target) (a : ℂ) (ha : a ∈ (d).chart.target)
    (hqa : ‖a‖ < r / 4)
    (hinner : ∀ z ∈ ball (0 : ℂ) r,
      (originalChartPoint C σ hSmooth p z).val default ∈
        pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v))
    (x : ComplexRationalPoint C σ)
    (hx : x ∈ movingDivisorLogOverlap C σ hSmooth p r hr hsub) :
    r / 2 < ‖(φ) x‖ ∧ ‖(φ) x‖ < r ∧
      ∃ Q : ComplexFibreAffinePoint C σ
        (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
          originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)),
        Q.val ≫
          (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
            originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)).ι =
            x.val ∧
        originalPointDivisorTransitionValue C σ hSmooth p a ha h0
          ((X).basicOpen v) τ hτ Q =
          Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle a ((φ) x)) := by
  let z : ℂ := (φ) x
  obtain ⟨hzball, hzx⟩ := movingDivisorInnerOpen_originalCoordinate
    C σ hSmooth p r hr hsub hx.1
  have hxsource : x ∈ (φ).source := hx.1.1
  have hztarget : z ∈ (φ).target := (φ).map_source hxsource
  have hzlower : r / 2 < ‖z‖ :=
    (movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p r hr hsub hztarget).mp
      (by simpa only [z, (φ).left_inv hxsource] using hx.2)
  have hzupper : ‖z‖ < r := by
    simpa only [mem_ball, dist_zero_right] using hzball
  have hz : z ∈ (d).chart.target := hsub hzball
  have hz0 : z ≠ 0 := by
    intro he
    simp only [he, norm_zero] at hzlower
    linarith
  have hxinner : x.val default ∈
      pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) := by
    have h := hinner z hzball
    rw [hzx] at h
    exact h
  have hxouter := movingDivisorOuterOpen_mem_originalPointDivisorOuterOpen
    C σ hSmooth p r hr hsub hqa hx.2
  let V := pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
    originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)
  let Q : ComplexFibreAffinePoint C σ V :=
    complexRationalPointLift C σ V x ⟨hxinner, hxouter⟩
  have hQ : Q.val ≫ V.ι = x.val :=
    congrArg Subtype.val (complexRationalPointLift_inclusion C σ V x ⟨hxinner, hxouter⟩)
  have hQz : Q.val ≫ V.ι = (originalChartPoint C σ hSmooth p z).val :=
    hQ.trans (congrArg Subtype.val hzx).symm
  have hratio := originalPointDivisorTransitionValue_eq_ratio C σ hSmooth p
    a z ha hz h0 b v τ hτ hι Q hQz hz0
  exact ⟨hzlower, hzupper, Q, hQ,
    hratio.trans (divisorLogCocycle_exp C σ hSmooth p r hr hsub hqa hzlower.le).symm⟩

/-- A bounded explicit presentation, retaining the actual divisor frames,
the physical cover, the original smooth sections and the literal Serre
pairing. This is evidence about the displayed data, not a classification. -/
structure OriginalPointDivisorLogarithmicPresentation
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (h0 : 0 ∈ (d).chart.target) (a : ℂ) (ha : a ∈ (d).chart.target)
    (hqa : ‖a‖ < r / 4) : Prop where
  inner_frame : Scheme.Modules.IsFrameOn
    (originalPointDivisorInnerSection C σ p (originalChartPoint C σ hSmooth p a)
      (originalPointCommonFrame C σ hSmooth p a ha W τ hτ)
      (originalFixedCommonFrame C σ hSmooth p a h0 W τ hτ)
      (originalPointCommonFrame_isFrame C σ hSmooth p a ha W τ hτ))
    (pointIdealCommonFrameOpen C σ hSmooth p a W)
  outer_frame : Scheme.Modules.IsFrameOn
    (originalPointDivisorOuterSection C σ p (originalChartPoint C σ hSmooth p a))
    (originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a))
  inner_contains : ∀ x : ComplexRationalPoint C σ,
    x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub →
      x.val default ∈ pointIdealCommonFrameOpen C σ hSmooth p a W
  outer_contains : ∀ x : ComplexRationalPoint C σ,
    x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub →
      x.val default ∈ originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)
  cover : (⊤ : ComplexFibreAnalyticOpen C σ) ≤
    iSup (movingDivisorPotentialCover C σ hSmooth p r hr hsub)
  overlap_value : ∀ x : ComplexRationalPoint C σ,
    x ∈ movingDivisorLogOverlap C σ hSmooth p r hr hsub →
      r / 2 < ‖(φ) x‖ ∧ ‖(φ) x‖ < r ∧
      ∃ Q : ComplexFibreAffinePoint C σ
        (pointIdealCommonFrameOpen C σ hSmooth p a W ⊓
          originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)),
        Q.val ≫
          (pointIdealCommonFrameOpen C σ hSmooth p a W ⊓
            originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)).ι =
            x.val ∧
        originalPointDivisorTransitionValue C σ hSmooth p a ha h0 W τ hτ Q =
          Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle a ((φ) x))
  coboundary :
    complexFibreOpenLineZeroRestrict C σ hSmooth O
      (show movingDivisorLogOverlap C σ hSmooth p r hr hsub ≤
        movingDivisorOuterOpen C σ hSmooth p r hr hsub from inf_le_right)
      (movingDivisorOuterSection C σ hSmooth p r hr hsub a hqa) -
    complexFibreOpenLineZeroRestrict C σ hSmooth O
      (show movingDivisorLogOverlap C σ hSmooth p r hr hsub ≤
        movingDivisorInnerOpen C σ hSmooth p r hr hsub from inf_le_left)
      (movingDivisorInnerSection C σ hSmooth p r hr hsub a hqa) =
        movingDivisorLogSection C σ hSmooth p r hr hsub a hqa
  inner_dbar :
    complexFibreOpenLineDbar C σ hSmooth O
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub)
      (movingDivisorInnerSection C σ hSmooth p r hr hsub a hqa) =
        complexFibreOpenLineOneRestrict C σ hSmooth O
          (show movingDivisorInnerOpen C σ hSmooth p r hr hsub ≤ ⊤ from le_top)
          (movingDivisorGlobalForm C σ hSmooth p r hr hsub a hqa)
  outer_dbar :
    complexFibreOpenLineDbar C σ hSmooth O
      (movingDivisorOuterOpen C σ hSmooth p r hr hsub)
      (movingDivisorOuterSection C σ hSmooth p r hr hsub a hqa) =
        complexFibreOpenLineOneRestrict C σ hSmooth O
          (show movingDivisorOuterOpen C σ hSmooth p r hr hsub ≤ ⊤ from le_top)
          (movingDivisorGlobalForm C σ hSmooth p r hr hsub a hqa)
  log_holomorphic : ComplexFibreOpenLineZeroHolomorphic C σ hSmooth O
    (movingDivisorLogOverlap C σ hSmooth p r hr hsub)
    (movingDivisorLogSection C σ hSmooth p r hr hsub a hqa)
  log_coordinate : ∀ z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (movingDivisorLogOverlap C σ hSmooth p r hr hsub) i).target},
    (movingDivisorLogSection C σ hSmooth p r hr hsub a hqa).val i z =
      divisorLogCocycle a z.val
  serre : ∀ η : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth,
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth O
      (complexFibreCanonicalUnitPartition C σ hSmooth)
      (complexFibreSmoothAreaDensityOfPartition C σ hSmooth O
        (complexFibreCanonicalUnitPartition C σ hSmooth))
      (complexFibreCanonicalUnitMetric C σ hSmooth)
      (complexFibreOpenFormDolbeaultClass C σ hSmooth O
        (movingDivisorGlobalForm C σ hSmooth p r hr hsub a hqa))
      ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm η) =
      holomorphicFormLocalPrimitive C σ hSmooth η i 0 a

/-- One original diagonal frame and one radius produce the displayed
logarithmic Dolbeault presentation for every sufficiently small moving
parameter, including zero. All frame and physical-domain data are constructed. -/
theorem exists_originalPointDivisor_logarithmicPresentation :
    ∃ (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b))
      (τ : Γ(I, (X).basicOpen v))
      (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
      (r : ℝ) (hr : 0 < r)
      (hsub : ball (0 : ℂ) r ⊆ (d).chart.target) (h0 : 0 ∈ (d).chart.target),
      (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
        coordinateFrameSection C σ hSmooth p b v ∧
      ∀ a : ℂ, ∀ hqa : ‖a‖ < r / 4, ∃ ha : a ∈ (d).chart.target,
        OriginalPointDivisorLogarithmicPresentation C σ hSmooth p
          ((X).basicOpen v) τ hτ r hr hsub h0 a ha hqa := by
  obtain ⟨b, v, τ, hτ, hι, r, hr, hdom, h0, hframes⟩ :=
    exists_originalGlobalPointIdeal_uniformFrames C σ hSmooth p
  have hsub : ball (0 : ℂ) r ⊆ (d).chart.target := by
    intro z hz
    exact (hdom (show (z, (0 : ℂ)) ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r from
      ⟨hz, mem_ball_self hr⟩)).1.1
  refine ⟨b, v, τ, hτ, r, hr, hsub, h0, hι, ?_⟩
  intro a hqa
  have haBall : a ∈ ball (0 : ℂ) r := by
    simp only [mem_ball, dist_zero_right]
    linarith
  obtain ⟨ha, hs, ht, hinner⟩ := hframes a haBall
  refine ⟨ha, {
    inner_frame := originalPointDivisorInnerSection_isFrame C σ hSmooth p
      (originalChartPoint C σ hSmooth p a)
      (originalPointCommonFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ)
      (originalFixedCommonFrame C σ hSmooth p a h0 ((X).basicOpen v) τ hτ) hs ht
    outer_frame := originalPointDivisorOuterSection_isFrame C σ hSmooth p
      (originalChartPoint C σ hSmooth p a)
    inner_contains := ?_
    outer_contains := fun x hx => movingDivisorOuterOpen_mem_originalPointDivisorOuterOpen
      C σ hSmooth p r hr hsub hqa hx
    cover := movingDivisorPotentialCover_top C σ hSmooth p r hr hsub
    overlap_value := originalPointDivisor_physicalOverlap C σ hSmooth p
      b v τ hτ hι r hr hsub h0 a ha hqa hinner
    coboundary := movingDivisorPotentials_coboundary C σ hSmooth p r hr hsub a hqa
    inner_dbar := movingDivisorInnerSection_dbar C σ hSmooth p r hr hsub a hqa
    outer_dbar := movingDivisorOuterSection_dbar C σ hSmooth p r hr hsub a hqa
    log_holomorphic := movingDivisorLogSection_holomorphic C σ hSmooth p r hr hsub a hqa
    log_coordinate := ?_
    serre := movingDivisorGlobalForm_serrePairing_eq_localAbelPrimitive
      C σ hSmooth p r hr hsub a hqa }⟩
  · intro x hx
    obtain ⟨hz, he⟩ := movingDivisorInnerOpen_originalCoordinate C σ hSmooth p r hr hsub hx
    have h := hinner ((φ) x) hz
    rw [he] at h
    exact h
  · intro z
    unfold movingDivisorLogSection
    exact complexFibreOpenLineZeroFromFrameOn_self C σ hSmooth O
      (movingDivisorLogOverlap C σ hSmooth p r hr hsub) i _ _ _ z

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
