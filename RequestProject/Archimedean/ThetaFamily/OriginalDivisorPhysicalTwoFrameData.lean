import RequestProject.Archimedean.ThetaFamily.OriginalDivisorPhysicalCoordinateData

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite Set Metric TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

attribute [local instance] physicalDataPointTopology

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "T" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O i

/-- Assemble the actual physical coordinate data from its constructed membership proofs. -/
private def physicalTwoFrameDataOfMemberships
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (h0 : (0 : ℂ) ∈ (d).chart.target)
    (ha : ∀ a : OriginalDivisorPhysicalParameterDisk r, a.val ∈ (d).chart.target)
    (htensor : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈
        divisorInnerOpen C σ hSmooth p ((T).basicOpen v))
    (hpointinner : ∀ (a : OriginalDivisorPhysicalParameterDisk r) (z : ℂ),
      z ∈ ball (0 : ℂ) r →
      (originalChartPoint C σ hSmooth p z).val default ∈
        pointIdealCommonFrameOpen C σ hSmooth p a.val ((T).basicOpen v))
    (hfamilyinner : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub →
      originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a.val) default ∈
        originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v))
    (horiginalinner : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub →
      x.val default ∈ pointIdealCommonFrameOpen C σ hSmooth p a.val ((T).basicOpen v))
    (hfamilyouter : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub →
      originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a.val) default ∈
        originalGlobalDivisorOuterOpen C σ p)
    (horiginalouter : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub →
      x.val default ∈ originalPointDivisorOuterOpen C σ p
        (originalChartPoint C σ hSmooth p a.val)) :
    TwoFrameFibreSectionSheaf.Data (B := originalDivisorPhysicalBase C σ r)
      (originalDivisorPhysicalFamilyFibres C σ hSmooth p r)
      (originalDivisorPhysicalPointFibres C σ hSmooth p r) := by
  classical
  refine {
    opens := originalDivisorPhysicalCover C σ hSmooth p r hr hsub
    covers := originalDivisorPhysicalCover_covers C σ hSmooth p r hr hsub
    familyCoord := physicalFamilyCoordinates C σ hSmooth p
      b v τ hτ r hr hsub hfamilyinner hfamilyouter
    originalCoord := (physicalOriginalCoordinateData C σ hSmooth p
      b v τ hτ hι r hr hsub h0 ha hpointinner horiginalinner horiginalouter).val
    transition := originalDivisorPhysicalTransition C σ hSmooth p r hr hsub
    family_change := by
      intro x ξ
      with_reducible exact (physicalFamilyCoordinates_change C σ hSmooth p
        b v τ hτ hι r hr hsub htensor hfamilyinner hfamilyouter x ξ)
    original_change := by
      intro x ξ
      with_reducible exact ((physicalOriginalCoordinateData C σ hSmooth p
        b v τ hτ hι r hr hsub h0 ha hpointinner horiginalinner horiginalouter).property x ξ) }

/-- Construct both whole-open coordinate systems and their two actual change laws
from one normalized tensor frame and its single product disk. -/
def originalDivisorPhysicalTwoFrameData
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (hmem : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈ (T).basicOpen v) :
    TwoFrameFibreSectionSheaf.Data (B := originalDivisorPhysicalBase C σ r)
      (originalDivisorPhysicalFamilyFibres C σ hSmooth p r)
      (originalDivisorPhysicalPointFibres C σ hSmooth p r) := by
  classical
  let W := (T).basicOpen v
  let U := originalDivisorPhysicalCover C σ hSmooth p r hr hsub
  have h0 : (0 : ℂ) ∈ (d).chart.target := hsub (mem_ball_self hr)
  have haball (a : OriginalDivisorPhysicalParameterDisk r) : a.val ∈ ball (0 : ℂ) r := by
    have ha := a.property
    simp only [mem_ball, dist_zero_right]
    linarith
  have ha (a : OriginalDivisorPhysicalParameterDisk r) : a.val ∈ (d).chart.target :=
    hsub (haball a)
  have htensor : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈ divisorInnerOpen C σ hSmooth p W :=
    fun w hw => productDisk_mem_frame_and_reset C σ hSmooth p b v r hr hmem w hw
  have hpointinner (a : OriginalDivisorPhysicalParameterDisk r) (z : ℂ)
      (hz : z ∈ ball (0 : ℂ) r) :
      (originalChartPoint C σ hSmooth p z).val default ∈
        pointIdealCommonFrameOpen C σ hSmooth p a.val W := by
    constructor
    · exact originalChartPoint_mem_globalFrameOpen C σ hSmooth p a.val z W
        ((evaluationSpec_mem_pointIdealFrameOpen C σ hSmooth p z a.val W).mpr
          (hmem (z, a.val) ⟨hz, haball a⟩))
    · exact originalChartPoint_mem_globalFrameOpen C σ hSmooth p 0 z W
        ((evaluationSpec_mem_pointIdealFrameOpen C σ hSmooth p z 0 W).mpr
          (hmem (z, 0) ⟨hz, mem_ball_self hr⟩))
  have hfamilyinner (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ)
      (hx : x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub) :
      originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a.val) default ∈
        originalGlobalDivisorInnerOpen C σ hSmooth p W := by
    obtain ⟨hz, hzx⟩ := movingDivisorInnerOpen_originalCoordinate C σ hSmooth p r hr hsub hx
    have h := originalPairPoint_mem_globalDivisorInnerOpen C σ hSmooth p W
      ((φ) x, a.val) (htensor _ ⟨hz, haball a⟩)
    simpa only [hzx] using h
  have horiginalinner (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ)
      (hx : x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub) :
      x.val default ∈ pointIdealCommonFrameOpen C σ hSmooth p a.val W := by
    obtain ⟨hz, hzx⟩ := movingDivisorInnerOpen_originalCoordinate C σ hSmooth p r hr hsub hx
    have h := hpointinner a ((φ) x) hz
    simpa only [hzx] using h
  have hfamilyouter (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ)
      (hx : x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub) :
      originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a.val) default ∈
        originalGlobalDivisorOuterOpen C σ p :=
    movingDivisorOuterOpen_range_subset_globalDivisorOuterOpen C σ hSmooth p
      r hr hsub a.property hx ⟨default, rfl⟩
  have horiginalouter (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ)
      (hx : x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub) :
      x.val default ∈ originalPointDivisorOuterOpen C σ p
        (originalChartPoint C σ hSmooth p a.val) :=
    movingDivisorOuterOpen_mem_originalPointDivisorOuterOpen C σ hSmooth p
      r hr hsub a.property hx
  exact physicalTwoFrameDataOfMemberships C σ hSmooth p
    b v τ hτ hι r hr hsub h0 ha htensor hpointinner
    hfamilyinner horiginalinner hfamilyouter horiginalouter

/-- On the actual fixed-parameter slice, the inner original coordinate is
literally the coordinate of the accepted moving/fixed original point frames.
The membership and target proofs may be any proofs of these same propositions. -/
theorem originalDivisorPhysicalTwoFrameData_originalCoord_inner
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (hmem : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈ (T).basicOpen v)
    (a : OriginalDivisorPhysicalParameterDisk r) (x : ComplexRationalPoint C σ)
    (hx : x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub)
    (hxU : x.val default ∈ pointIdealCommonFrameOpen C σ hSmooth p a.val ((T).basicOpen v))
    (ha : a.val ∈ (d).chart.target) (h0 : 0 ∈ (d).chart.target) :
    (originalDivisorPhysicalTwoFrameData C σ hSmooth p b v τ hτ hι r hr hsub hmem).originalCoord
      false ⟨(x, a), hx⟩ =
      originalPointDivisorFrameCoordinates C σ p (originalChartPoint C σ hSmooth p a.val)
        (pointIdealCommonFrameOpen C σ hSmooth p a.val ((T).basicOpen v))
        (originalPointDivisorInnerSection C σ p (originalChartPoint C σ hSmooth p a.val)
          (originalPointCommonFrame C σ hSmooth p a.val ha ((T).basicOpen v) τ hτ)
          (originalFixedCommonFrame C σ hSmooth p a.val h0 ((T).basicOpen v) τ hτ)
          (originalPointCommonFrame_isFrame C σ hSmooth p a.val ha ((T).basicOpen v) τ hτ))
        (originalPointDivisorInnerSection_isFrame C σ hSmooth p
          (originalChartPoint C σ hSmooth p a.val) _ _
          (originalPointCommonFrame_isFrame C σ hSmooth p a.val ha ((T).basicOpen v) τ hτ)
          (originalFixedCommonFrame_isFrame C σ hSmooth p a.val h0 ((T).basicOpen v) τ hτ))
        x hxU := rfl

/-- The outer original coordinate on the slice is the canonical original
point-divisor outer frame coordinate, with its actual geometric fibre. -/
theorem originalDivisorPhysicalTwoFrameData_originalCoord_outer
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (hmem : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈ (T).basicOpen v)
    (a : OriginalDivisorPhysicalParameterDisk r) (x : ComplexRationalPoint C σ)
    (hx : x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub)
    (hxO : x.val default ∈
      originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a.val)) :
    (originalDivisorPhysicalTwoFrameData C σ hSmooth p b v τ hτ hι r hr hsub hmem).originalCoord
      true ⟨(x, a), hx⟩ =
      originalPointDivisorFrameCoordinates C σ p (originalChartPoint C σ hSmooth p a.val)
        (originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a.val))
        (originalPointDivisorOuterSection C σ p (originalChartPoint C σ hSmooth p a.val))
        (originalPointDivisorOuterSection_isFrame C σ hSmooth p
          (originalChartPoint C σ hSmooth p a.val)) x hxO := rfl

/-- One generator and radius construct actual data with the stated physical
cover and the original logarithmic transition, without a supplied comparison. -/
theorem exists_originalDivisorPhysicalTwoFrameData :
    ∃ (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target),
      ∃ D : TwoFrameFibreSectionSheaf.Data (B := originalDivisorPhysicalBase C σ r)
        (originalDivisorPhysicalFamilyFibres C σ hSmooth p r)
        (originalDivisorPhysicalPointFibres C σ hSmooth p r),
      D.opens = originalDivisorPhysicalCover C σ hSmooth p r hr hsub ∧
      ∀ x : (D.opens false ⊓ D.opens true : Opens (originalDivisorPhysicalBase C σ r)),
        D.transition x = Complex.exp (((2 : ℂ) * Real.pi * Complex.I) *
          divisorLogCocycle x.val.2.val ((φ) x.val.1)) := by
  obtain ⟨b, v, _, τ, hτ, hι, r, hr, hdom, hmem⟩ :=
    tensorDiagonal_exists_moduleFrame C σ hSmooth p
  have hsub : ball (0 : ℂ) r ⊆ (d).chart.target := by
    intro z hz
    exact (hdom (show (z, (0 : ℂ)) ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r from
      ⟨hz, mem_ball_self hr⟩)).1.1
  refine ⟨r, hr, hsub,
    originalDivisorPhysicalTwoFrameData C σ hSmooth p b v τ hτ hι r hr hsub hmem,
    rfl, ?_⟩
  intro x
  rfl

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
