import RequestProject.Archimedean.ThetaFamily.OriginalDivisorAnalyticRealization

/-!
# Original divisor coordinates on every physical parameter-slice subopen

The slice coefficient maps are identified with the independently literal
original point-divisor frame coordinates on every subopen of the physical
inner or outer domain. All algebraic frame-open memberships are derived
from the same constructed diagonal frame and radius. Equality of coefficient
functions then identifies their analytic-germ predicates in the original
curve atlas, without a new fibre comparison or classification theorem.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite Set Metric TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
open TwoFrameFibreSectionSheaf ScalarAnalyticFibreSections

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance sliceCoordinatePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "R" => originalDivisorFrameChoice C σ hSmooth p
local notation "T" => tensorScheme C σ hSmooth p
local notation "W" => Scheme.basicOpen (T) (OriginalDivisorFrameChoice.v (R))
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "D" => originalDivisorRealizationData C σ hSmooth p
local notation "U" => movingDivisorInnerOpen C σ hSmooth p
  (OriginalDivisorFrameChoice.r (R)) (OriginalDivisorFrameChoice.positive (R))
  (OriginalDivisorFrameChoice.target (R))
local notation "V₁" => movingDivisorOuterOpen C σ hSmooth p
  (OriginalDivisorFrameChoice.r (R)) (OriginalDivisorFrameChoice.positive (R))
  (OriginalDivisorFrameChoice.target (R))
local notation "P" => analyticGerms (M := ComplexRationalPoint C σ) (𝓘(ℂ, ℂ))

/-- The constructed radius contains the original zero parameter. -/
theorem originalDivisorSlice_zero_mem : (0 : ℂ) ∈ (d).chart.target :=
  (R).target (mem_ball_self (R).positive)

variable (a : ℂ) (ha : ‖a‖ < OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p) / 4)
include ha

/-- The actual parameter bound supplies membership in the original chart target. -/
theorem originalDivisorSlice_parameter_mem : a ∈ (d).chart.target := by
  apply (R).target
  simp only [mem_ball, dist_zero_right]
  have hr := (R).positive
  linarith

/-- Every physical inner point lies in both original ideal frame opens,
using the same constructed tensor-frame product disk for (z,a) and (z,0). -/
theorem originalDivisorSlice_inner_mem (x : ComplexRationalPoint C σ) (hx : x ∈ U) :
    x.val default ∈ pointIdealCommonFrameOpen C σ hSmooth p a W := by
  obtain ⟨hz, hzx⟩ := movingDivisorInnerOpen_originalCoordinate
    C σ hSmooth p (R).r (R).positive (R).target hx
  have haball : a ∈ ball (0 : ℂ) (R).r := by
    simp only [mem_ball, dist_zero_right]
    have hr := (R).positive
    linarith
  let z : ℂ := complexFibreLineFrameChart C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ p) x
  have hza : (originalChartPoint C σ hSmooth p z).val default ∈
      pointIdealGlobalFrameOpen C σ hSmooth p a W :=
    originalChartPoint_mem_globalFrameOpen C σ hSmooth p a z W
      ((evaluationSpec_mem_pointIdealFrameOpen C σ hSmooth p z a W).mpr
        ((R).membership (z, a) ⟨hz, haball⟩))
  have hz0 : (originalChartPoint C σ hSmooth p z).val default ∈
      pointIdealGlobalFrameOpen C σ hSmooth p 0 W :=
    originalChartPoint_mem_globalFrameOpen C σ hSmooth p 0 z W
      ((evaluationSpec_mem_pointIdealFrameOpen C σ hSmooth p z 0 W).mpr
        ((R).membership (z, 0) ⟨hz, mem_ball_self (R).positive⟩))
  have hboth : (originalChartPoint C σ hSmooth p z).val default ∈
      pointIdealCommonFrameOpen C σ hSmooth p a W := ⟨hza, hz0⟩
  rw [show originalChartPoint C σ hSmooth p z = x from hzx] at hboth
  exact hboth

/-- The physical outer domain gives the genuine original support-complement membership. -/
theorem originalDivisorSlice_outer_mem (x : ComplexRationalPoint C σ) (hx : x ∈ V₁) :
    x.val default ∈ originalPointDivisorOuterOpen C σ p
      (originalChartPoint C σ hSmooth p a) :=
  movingDivisorOuterOpen_mem_originalPointDivisorOuterOpen C σ hSmooth p
    (R).r (R).positive (R).target ha hx

local notation "DS" => Data.pullback
  (B := originalDivisorPhysicalBase C σ (OriginalDivisorFrameChoice.r (R)))
  (Y := TopCat.of (ComplexRationalPoint C σ))
  (F := originalDivisorPhysicalFamilyFibres C σ hSmooth p
    (OriginalDivisorFrameChoice.r (R)))
  (G := originalDivisorPhysicalPointFibres C σ hSmooth p
    (OriginalDivisorFrameChoice.r (R)))
  (originalCurveSlice C σ (OriginalDivisorFrameChoice.r (R)) a ha)
  (Continuous.prodMk_left (Subtype.mk a ha : OriginalDivisorPhysicalParameterDisk (OriginalDivisorFrameChoice.r (R)))) D

/-- On every physical inner subopen, the sliced original coefficient function
is the literal accepted original point-divisor inner-frame coefficient. -/
theorem originalDivisorSlice_originalCoeff_inner
    (V : ComplexFibreAnalyticOpen C σ) (hV : V ≤ U)
    (s : ∀ x : V, GeometricComplexPointFibre
      (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val.val) :
    (fun x : V => (DS).originalCoord false ⟨x.val, hV x.property⟩ (s x)) =
      (fun x : V => originalPointDivisorFrameCoordinates C σ p
        (originalChartPoint C σ hSmooth p a)
        (pointIdealCommonFrameOpen C σ hSmooth p a W)
        (originalPointDivisorInnerSection C σ p (originalChartPoint C σ hSmooth p a)
          (originalPointCommonFrame C σ hSmooth p a
            (originalDivisorSlice_parameter_mem C σ hSmooth p a ha) W (R).τ (R).frame)
          (originalFixedCommonFrame C σ hSmooth p a
            (originalDivisorSlice_zero_mem C σ hSmooth p) W (R).τ (R).frame)
          (originalPointCommonFrame_isFrame C σ hSmooth p a
            (originalDivisorSlice_parameter_mem C σ hSmooth p a ha) W (R).τ (R).frame))
        (originalPointDivisorInnerSection_isFrame C σ hSmooth p
          (originalChartPoint C σ hSmooth p a) _ _
          (originalPointCommonFrame_isFrame C σ hSmooth p a
            (originalDivisorSlice_parameter_mem C σ hSmooth p a ha) W (R).τ (R).frame)
          (originalFixedCommonFrame_isFrame C σ hSmooth p a
            (originalDivisorSlice_zero_mem C σ hSmooth p) W (R).τ (R).frame))
        x.val (originalDivisorSlice_inner_mem C σ hSmooth p a ha x.val (hV x.property)) (s x)) := by
  funext x
  have he := originalDivisorPhysicalTwoFrameData_originalCoord_inner C σ hSmooth p
    (R).b (R).v (R).τ (R).frame (R).equation (R).r (R).positive (R).target (R).membership
    ⟨a, ha⟩ x.val (hV x.property)
    (originalDivisorSlice_inner_mem C σ hSmooth p a ha x.val (hV x.property))
    (originalDivisorSlice_parameter_mem C σ hSmooth p a ha)
    (originalDivisorSlice_zero_mem C σ hSmooth p)
  exact congrArg
    (fun e : GeometricComplexPointFibre
      (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val.val ≃ₗ[ℂ] ℂ =>
      e (s x)) he

/-- On every physical outer subopen, the sliced original coefficient is the
literal canonical original point-divisor outer-frame coefficient. -/
theorem originalDivisorSlice_originalCoeff_outer
    (V : ComplexFibreAnalyticOpen C σ) (hV : V ≤ V₁)
    (s : ∀ x : V, GeometricComplexPointFibre
      (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val.val) :
    (fun x : V => (DS).originalCoord true ⟨x.val, hV x.property⟩ (s x)) =
      (fun x : V => originalPointDivisorFrameCoordinates C σ p
        (originalChartPoint C σ hSmooth p a)
        (originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a))
        (originalPointDivisorOuterSection C σ p (originalChartPoint C σ hSmooth p a))
        (originalPointDivisorOuterSection_isFrame C σ hSmooth p
          (originalChartPoint C σ hSmooth p a))
        x.val (originalDivisorSlice_outer_mem C σ hSmooth p a ha x.val (hV x.property)) (s x)) := by
  funext x
  have he := originalDivisorPhysicalTwoFrameData_originalCoord_outer C σ hSmooth p
    (R).b (R).v (R).τ (R).frame (R).equation (R).r (R).positive (R).target (R).membership
    ⟨a, ha⟩ x.val (hV x.property)
    (originalDivisorSlice_outer_mem C σ hSmooth p a ha x.val (hV x.property))
  exact congrArg
    (fun e : GeometricComplexPointFibre
      (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val.val ≃ₗ[ℂ] ℂ =>
      e (s x)) he

/-- Equality of the actual coefficient functions identifies their analytic
predicates on every inner subopen of the original curve. -/
theorem originalDivisorSlice_originalCoeff_inner_analytic_iff
    (V : ComplexFibreAnalyticOpen C σ) (hV : V ≤ U)
    (s : ∀ x : V, GeometricComplexPointFibre
      (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val.val) :
    letI := complexFibreChartedSpace C σ hSmooth
    (P).pred (fun x : V => (DS).originalCoord false ⟨x.val, hV x.property⟩ (s x)) ↔
      (P).pred (fun x : V => originalPointDivisorFrameCoordinates C σ p
        (originalChartPoint C σ hSmooth p a)
        (pointIdealCommonFrameOpen C σ hSmooth p a W)
        (originalPointDivisorInnerSection C σ p (originalChartPoint C σ hSmooth p a)
          (originalPointCommonFrame C σ hSmooth p a
            (originalDivisorSlice_parameter_mem C σ hSmooth p a ha) W (R).τ (R).frame)
          (originalFixedCommonFrame C σ hSmooth p a
            (originalDivisorSlice_zero_mem C σ hSmooth p) W (R).τ (R).frame)
          (originalPointCommonFrame_isFrame C σ hSmooth p a
            (originalDivisorSlice_parameter_mem C σ hSmooth p a ha) W (R).τ (R).frame))
        (originalPointDivisorInnerSection_isFrame C σ hSmooth p
          (originalChartPoint C σ hSmooth p a) _ _
          (originalPointCommonFrame_isFrame C σ hSmooth p a
            (originalDivisorSlice_parameter_mem C σ hSmooth p a ha) W (R).τ (R).frame)
          (originalFixedCommonFrame_isFrame C σ hSmooth p a
            (originalDivisorSlice_zero_mem C σ hSmooth p) W (R).τ (R).frame))
        x.val (originalDivisorSlice_inner_mem C σ hSmooth p a ha x.val (hV x.property)) (s x)) := by
  letI := complexFibreChartedSpace C σ hSmooth
  rw [originalDivisorSlice_originalCoeff_inner C σ hSmooth p a ha V hV s]

/-- The outer coefficient identification likewise holds as an exact
analytic-germ predicate equivalence on every original curve subopen. -/
theorem originalDivisorSlice_originalCoeff_outer_analytic_iff
    (V : ComplexFibreAnalyticOpen C σ) (hV : V ≤ V₁)
    (s : ∀ x : V, GeometricComplexPointFibre
      (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val.val) :
    letI := complexFibreChartedSpace C σ hSmooth
    (P).pred (fun x : V => (DS).originalCoord true ⟨x.val, hV x.property⟩ (s x)) ↔
      (P).pred (fun x : V => originalPointDivisorFrameCoordinates C σ p
        (originalChartPoint C σ hSmooth p a)
        (originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a))
        (originalPointDivisorOuterSection C σ p (originalChartPoint C σ hSmooth p a))
        (originalPointDivisorOuterSection_isFrame C σ hSmooth p
          (originalChartPoint C σ hSmooth p a))
        x.val (originalDivisorSlice_outer_mem C σ hSmooth p a ha x.val (hV x.property)) (s x)) := by
  letI := complexFibreChartedSpace C σ hSmooth
  rw [originalDivisorSlice_originalCoeff_outer C σ hSmooth p a ha V hV s]

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
